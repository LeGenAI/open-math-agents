import OMAStatements.S_mo_353169
import Mathlib

namespace Sol

open OMA.S_mo_353169

-- Part 1: the single-branch swap on the tree

theorem flip_nil : ∀ k : ℕ, flipAt k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem flip_invol : ∀ (k : ℕ) (v : List ℕ), flipAt k (flipAt k v) = v
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (_ + 2) :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, 0 :: r => by
    show 0 :: flipAt k (flipAt k r) = 0 :: r
    rw [flip_invol k r]
  | _ + 1, (_ + 1) :: _ => rfl

theorem flip_len : ∀ (k : ℕ) (v : List ℕ), (flipAt k v).length = v.length
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (_ + 2) :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, 0 :: r => by
    show (0 :: flipAt k r).length = (0 :: r).length
    simp only [List.length_cons, flip_len k r]
  | _ + 1, (_ + 1) :: _ => rfl

theorem flip_short : ∀ (k : ℕ) (v : List ℕ), v.length ≤ k → flipAt k v = v
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, 0 :: r, h => by
    show 0 :: flipAt k r = 0 :: r
    rw [flip_short k r (by simpa using h)]
  | _ + 1, (_ + 1) :: _, _ => rfl

theorem flip_mem : ∀ (k : ℕ) (v : List ℕ) (x : ℕ), x ∈ flipAt k v → x < 2 ∨ x ∈ v
  | 0, [], _, h => Or.inr h
  | 0, 0 :: r, x, h => by
    change x ∈ 1 :: r at h
    rcases List.mem_cons.mp h with h | h
    · left; omega
    · right; exact List.mem_cons_of_mem _ h
  | 0, 1 :: r, x, h => by
    change x ∈ 0 :: r at h
    rcases List.mem_cons.mp h with h | h
    · left; omega
    · right; exact List.mem_cons_of_mem _ h
  | 0, (_ + 2) :: _, _, h => Or.inr h
  | _ + 1, [], _, h => Or.inr h
  | k + 1, 0 :: r, x, h => by
    change x ∈ 0 :: flipAt k r at h
    rcases List.mem_cons.mp h with h | h
    · left; omega
    · rcases flip_mem k r x h with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem _ h'
  | _ + 1, (_ + 1) :: _, _, h => Or.inr h

theorem flip_tv (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    ∀ v : List ℕ, IsTreeVertex q v → IsTreeVertex q (flipAt (k + 1) v)
  | [], hv => hv
  | 0 :: r, hv => by
    have hv' : 0 < q + 1 ∧ ∀ x ∈ r, x < q := hv
    show 0 < q + 1 ∧ ∀ x ∈ flipAt k r, x < q
    refine ⟨hv'.1, fun x hx => ?_⟩
    rcases flip_mem k r x hx with h | h
    · omega
    · exact hv'.2 x h
  | (_ + 1) :: _, hv => hv

theorem flip_snoc : ∀ (k : ℕ) (u : List ℕ) (c : ℕ), ∃ c', flipAt k (u ++ [c]) = flipAt k u ++ [c']
  | 0, [], 0 => ⟨1, rfl⟩
  | 0, [], 1 => ⟨0, rfl⟩
  | 0, [], (n + 2) => ⟨n + 2, rfl⟩
  | 0, 0 :: _, c => ⟨c, rfl⟩
  | 0, 1 :: _, c => ⟨c, rfl⟩
  | 0, (_ + 2) :: _, c => ⟨c, rfl⟩
  | k + 1, [], 0 => ⟨0, show 0 :: flipAt k [] = [0] by rw [flip_nil]⟩
  | _ + 1, [], (n + 1) => ⟨n + 1, rfl⟩
  | k + 1, 0 :: r, c => by
    obtain ⟨c', h⟩ := flip_snoc k r c
    exact ⟨c', show 0 :: flipAt k (r ++ [c]) = (0 :: flipAt k r) ++ [c'] by
      rw [h, List.cons_append]⟩
  | _ + 1, (_ + 1) :: _, c => ⟨c, rfl⟩

theorem flip_child (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (u v : List ℕ) (h : IsChild q u v) :
    IsChild q (flipAt (k + 1) u) (flipAt (k + 1) v) := by
  obtain ⟨hu, hv, c, rfl⟩ := h
  obtain ⟨c', hc'⟩ := flip_snoc (k + 1) u c
  exact ⟨flip_tv q hq k u hu, flip_tv q hq k _ hv, c', hc'⟩

theorem flip_adj (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (u v : List ℕ) :
    IsAdj q u v ↔ IsAdj q (flipAt (k + 1) u) (flipAt (k + 1) v) := by
  have fwd : ∀ u v : List ℕ, IsAdj q u v → IsAdj q (flipAt (k + 1) u) (flipAt (k + 1) v) := by
    intro u v h
    rcases h with h | h
    · exact Or.inl (flip_child q hq k u v h)
    · exact Or.inr (flip_child q hq k v u h)
  constructor
  · exact fwd u v
  · intro h
    have h2 := fwd _ _ h
    rwa [flip_invol, flip_invol] at h2

theorem flip_rep : ∀ k : ℕ, flipAt k (List.replicate k 0 ++ [0]) = List.replicate k 0 ++ [1]
  | 0 => rfl
  | k + 1 => by
    show 0 :: flipAt k (List.replicate k 0 ++ [0]) = 0 :: (List.replicate k 0 ++ [1])
    rw [flip_rep k]

theorem tv_rep (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : IsTreeVertex q (List.replicate (k + 1) 0 ++ [0]) := by
  show 0 < q + 1 ∧ ∀ x ∈ List.replicate k 0 ++ [0], x < q
  refine ⟨by omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · rw [List.eq_of_mem_replicate h]; omega
  · rw [List.mem_singleton.mp h]; omega

-- Part 1: boundary ends

theorem azb_ne (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) : ∀ k : ℕ, allZeroBefore (k + 1) ξ = false
  | 0 => by
    show (decide (ξ 0 = 0) && true) = false
    simp [h]
  | k + 1 => by
    show (decide (ξ (k + 1) = 0) && allZeroBefore (k + 1) ξ) = false
    simp only [azb_ne ξ h k, Bool.and_false]

theorem azb_zero : ∀ k : ℕ, allZeroBefore k (fun _ => 0) = true
  | 0 => rfl
  | k + 1 => by
    show (decide ((0 : ℕ) = 0) && allZeroBefore k (fun _ => 0)) = true
    simp [azb_zero k]

theorem fe_fix (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) (k : ℕ) : flipEnd (k + 1) ξ = ξ := by
  funext i
  have hz := azb_ne ξ h k
  simp [flipEnd, hz]

theorem fe_move (R : ℕ) : flipEnd R (fun _ => 0) ≠ (fun _ => 0) := by
  intro h
  have h1 := congrFun h R
  simp [flipEnd, azb_zero R] at h1

def hE (a b : ℕ) : ℕ → ℕ := fun i => if i = 0 then a else b

theorem hE_zero (a b : ℕ) : hE a b 0 = a := by simp [hE]

theorem hE_pos (a b i : ℕ) (h : i ≠ 0) : hE a b i = b := by simp [hE, h]

theorem isEnd_hE (q a b : ℕ) (ha : a < q + 1) (hb : b < q) : IsEnd q (hE a b) :=
  ⟨(hE_zero a b).trans_lt ha, fun i hi => (hE_pos a b i (by omega)).trans_lt hb⟩

theorem hE_ne_head (a b a' b' : ℕ) (h : a ≠ a') : hE a b ≠ hE a' b' := by
  intro e
  have h1 := congrFun e 0
  rw [hE_zero, hE_zero] at h1
  exact h h1

theorem hE_ne_tail (a b a' b' : ℕ) (h : b ≠ b') : hE a b ≠ hE a' b' := by
  intro e
  have h1 := congrFun e 1
  rw [hE_pos a b 1 one_ne_zero, hE_pos a' b' 1 one_ne_zero] at h1
  exact h h1

theorem hE_head_ne (a b : ℕ) (h : a ≠ 0) : hE a b 0 ≠ 0 := by
  rw [hE_zero]; exact h

theorem p1 : ∀ q R : Nat, 2 ≤ q → 1 ≤ R →
      (∀ v, flipAt R (flipAt R v) = v) ∧
      (∀ v, vertexType (flipAt R v) = vertexType v) ∧
      (∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt R v)) ∧
      (∀ u v, IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v)) ∧
      (∀ v, v.length ≤ R → flipAt R v = v) ∧
      (IsTreeVertex q (List.replicate R 0 ++ [0]) ∧
       flipAt R (List.replicate R 0 ++ [0]) ≠ List.replicate R 0 ++ [0]) ∧
      (∃ ξ₁ ξ₂ ξ₃ ξ₄ : Nat → Nat,
        IsEnd q ξ₁ ∧ IsEnd q ξ₂ ∧ IsEnd q ξ₃ ∧ IsEnd q ξ₄ ∧
        ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃ ∧
        flipEnd R ξ₁ = ξ₁ ∧ flipEnd R ξ₂ = ξ₂ ∧ flipEnd R ξ₃ = ξ₃ ∧
        flipEnd R ξ₄ ≠ ξ₄) := by
  intro q R hq hR
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  refine ⟨flip_invol (k + 1), fun v => ?_, flip_tv q hq k, flip_adj q hq k,
    flip_short (k + 1), ⟨tv_rep q hq k, ?_⟩, ?_⟩
  · show (flipAt (k + 1) v).length % 2 = v.length % 2
    rw [flip_len]
  · rw [flip_rep]
    intro h
    have h' := List.append_cancel_left h
    simp at h'
  · refine ⟨hE 1 1, hE 1 0, hE 2 0, fun _ => 0,
      isEnd_hE q 1 1 (by omega) (by omega), isEnd_hE q 1 0 (by omega) (by omega),
      isEnd_hE q 2 0 (by omega) (by omega),
      ⟨by show 0 < q + 1; omega, fun i _ => by show 0 < q; omega⟩,
      hE_ne_tail 1 1 1 0 (by norm_num), hE_ne_head 1 1 2 0 (by norm_num),
      hE_ne_head 1 0 2 0 (by norm_num),
      fe_fix _ (hE_head_ne 1 1 (by norm_num)) k, fe_fix _ (hE_head_ne 1 0 (by norm_num)) k,
      fe_fix _ (hE_head_ne 2 0 (by norm_num)) k, fe_move (k + 1)⟩

-- Part 2: three fixed points force a scalar matrix

theorem p2 : ∀ M : IntMat2, intMat2Det M ≠ 0 →
      ∀ P₁ P₂ P₃ : P1Pt,
        ¬ P1Eq P₁ P₂ → ¬ P1Eq P₁ P₃ → ¬ P1Eq P₂ P₃ →
        P1Eq (pgl2Act M P₁) P₁ → P1Eq (pgl2Act M P₂) P₂ → P1Eq (pgl2Act M P₃) P₃ →
        (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
        ∀ P : P1Pt, P1Eq (pgl2Act M P) P := by
  rintro ⟨a, b, c, d⟩ hdet ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ h12 h13 h23 e1 e2 e3
  simp only [P1Eq, pgl2Act, intMat2Det] at hdet h12 h13 h23 e1 e2 e3 ⊢
  have d12 : x1 * y2 - x2 * y1 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : x1 * y3 - x3 * y1 ≠ 0 := sub_ne_zero.mpr h13
  have d23 : x2 * y3 - x3 * y2 ≠ 0 := sub_ne_zero.mpr h23
  have hD : (x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero d12 d13) d23
  have hb : b * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
    linear_combination (x2 * x3 * (x2 * y3 - x3 * y2)) * e1
      - (x1 * x3 * (x1 * y3 - x3 * y1)) * e2 + (x1 * x2 * (x1 * y2 - x2 * y1)) * e3
  have hc : c * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
    linear_combination (-(y2 * y3 * (x2 * y3 - x3 * y2))) * e1
      + (y1 * y3 * (x1 * y3 - x3 * y1)) * e2 - (y1 * y2 * (x1 * y2 - x2 * y1)) * e3
  have had : (a - d) * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
    linear_combination (-((x2 * y3 - x3 * y2) * (x2 * y3 + x3 * y2))) * e1
      + ((x1 * y3 - x3 * y1) * (x1 * y3 + x3 * y1)) * e2
      - ((x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1)) * e3
  have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hD
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hD
  have had0 : a = d := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_right hD)
  subst hb0 hc0 had0
  exact ⟨⟨rfl, rfl, rfl, fun ha => hdet (by subst ha; ring)⟩, fun P => by ring⟩

-- Part 3: spheres and the two counting gaps

theorem tvSnoc (q a : ℕ) (r : List ℕ) (c : ℕ) :
    IsTreeVertex q (a :: r ++ [c]) ↔ IsTreeVertex q (a :: r) ∧ c < q := by
  show (a < q + 1 ∧ ∀ x ∈ r ++ [c], x < q) ↔ (a < q + 1 ∧ ∀ x ∈ r, x < q) ∧ c < q
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨⟨ha, fun x hx => hr x (List.mem_append_left _ hx)⟩,
      hr c (List.mem_append_right _ (List.mem_singleton_self c))⟩
  · rintro ⟨⟨ha, hr⟩, hc⟩
    refine ⟨ha, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hr x hx
    · rw [List.mem_singleton.mp hx]; exact hc

theorem exSnoc : ∀ (v : List ℕ), v ≠ [] → ∃ w c, v = w ++ [c]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: r, _ => by
    obtain ⟨w, c, hw⟩ := exSnoc (b :: r) (List.cons_ne_nil b r)
    exact ⟨a :: w, c, by rw [hw, List.cons_append]⟩

theorem spMem (q : ℕ) : ∀ (R : ℕ) (v : List ℕ),
    v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R
  | 0, v => by
    show v ∈ [([] : List ℕ)] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      exact ⟨trivial, rfl⟩
    · rintro ⟨_, hl⟩
      exact List.mem_singleton.mpr (List.eq_nil_of_length_eq_zero hl)
  | 1, v => by
    show v ∈ (List.range (q + 1)).map (fun a => [a]) ↔ _
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨⟨List.mem_range.mp ha, fun x hx => by simp at hx⟩, rfl⟩
    · rintro ⟨htv, hl⟩
      rcases v with _ | ⟨a, _ | ⟨b, r⟩⟩
      · simp at hl
      · have h' : a < q + 1 ∧ ∀ x ∈ ([] : List ℕ), x < q := htv
        exact List.mem_map.mpr ⟨a, List.mem_range.mpr h'.1, rfl⟩
      · simp only [List.length_cons] at hl
        omega
  | R + 2, v => by
    show v ∈ (sphereVerts q (R + 1)).flatMap
      (fun v => (List.range q).map (fun c => v ++ [c])) ↔ _
    constructor
    · intro h
      obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      obtain ⟨htw, hlw⟩ := (spMem q (R + 1) w).mp hw
      rcases w with _ | ⟨a, r⟩
      · simp only [List.length_nil] at hlw
        omega
      · refine ⟨(tvSnoc q a r c).mpr ⟨htw, List.mem_range.mp hc⟩, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hlw ⊢
        omega
    · rintro ⟨htv, hl⟩
      obtain ⟨w, c, rfl⟩ := exSnoc v (by rintro rfl; simp only [List.length_nil] at hl; omega)
      rcases w with _ | ⟨a, r⟩
      · simp only [List.nil_append, List.length_singleton] at hl
        omega
      · obtain ⟨htw, hc⟩ := (tvSnoc q a r c).mp htv
        refine List.mem_flatMap.mpr ⟨a :: r, (spMem q (R + 1) (a :: r)).mpr ⟨htw, ?_⟩,
          List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩
        simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hl ⊢
        omega

theorem lenFlat (q : ℕ) : ∀ (l : List (List ℕ)),
    (l.flatMap (fun v => (List.range q).map (fun c => v ++ [c]))).length = l.length * q
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, lenFlat q l, List.length_map,
      List.length_range, List.length_cons]
    ring

theorem spLen (q : ℕ) : ∀ (R : ℕ), 1 ≤ R → (sphereVerts q R).length = (q + 1) * q ^ (R - 1)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    show ((List.range (q + 1)).map (fun a => [a])).length = (q + 1) * q ^ (1 - 1)
    rw [List.length_map, List.length_range]
    simp
  | R + 2, _ => by
    show ((sphereVerts q (R + 1)).flatMap
      (fun v => (List.range q).map (fun c => v ++ [c]))).length = (q + 1) * q ^ (R + 2 - 1)
    rw [lenFlat, spLen q (R + 1) (by omega), show R + 1 - 1 = R by omega,
      show R + 2 - 1 = R + 1 by omega]
    ring

theorem natFact_eq : ∀ n : ℕ, natFact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by
    rw [show natFact (n + 1) = (n + 1) * natFact n from rfl, natFact_eq n, Nat.factorial_succ]

theorem gap1 (p R : ℕ) (hp : 2 ≤ p) (hR : 2 ≤ R) :
    p ^ 3 < (natFact p) ^ (sphereVerts p R).length := by
  rw [spLen p R (by omega), natFact_eq]
  have h2 : 2 ≤ Nat.factorial p := by
    have h := Nat.factorial_le hp
    rwa [Nat.factorial_two] at h
  have hpow : p ≤ p ^ (R - 1) := Nat.le_self_pow (by omega) p
  have hlen : 3 * p ≤ (p + 1) * p ^ (R - 1) :=
    calc 3 * p ≤ (p + 1) * p := by nlinarith
      _ ≤ (p + 1) * p ^ (R - 1) := Nat.mul_le_mul_left _ hpow
  calc p ^ 3 < (2 ^ p) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
    _ = 2 ^ (3 * p) := by ring
    _ ≤ 2 ^ ((p + 1) * p ^ (R - 1)) := Nat.pow_le_pow_right (by norm_num) hlen
    _ ≤ (Nat.factorial p) ^ ((p + 1) * p ^ (R - 1)) := Nat.pow_le_pow_left h2 _

theorem gap2 (p : ℕ) (hp : 5 ≤ p) : p * (p * p - 1) < natFact (p + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  have e : (n + 2) * (n + 2) - 1 = (n + 1) * (n + 3) := Nat.sub_eq_of_eq_add (by ring)
  have hF : natFact (n + 2 + 1) = (n + 3) * ((n + 2) * ((n + 1) * natFact n)) := rfl
  have h2 : 2 ≤ natFact n := by
    rw [natFact_eq]
    have h := Nat.factorial_le (show 2 ≤ n by omega)
    rwa [Nat.factorial_two] at h
  have hpos : 0 < (n + 2) * ((n + 1) * (n + 3)) := by positivity
  rw [e, hF]
  nlinarith [Nat.mul_le_mul_left ((n + 2) * ((n + 1) * (n + 3))) h2]

-- Part 4a: rigidity of the rationals

theorem rat_rigid (σ : ℚ → ℚ) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hadd : ∀ x y : ℚ, σ (x + y) = σ x + σ y) (hmul : ∀ x y : ℚ, σ (x * y) = σ x * σ y)
    (x : ℚ) : σ x = x := by
  let f : ℚ →+* ℚ :=
    { toFun := σ
      map_one' := h1
      map_mul' := hmul
      map_zero' := h0
      map_add' := hadd }
  have hf : f = RingHom.id ℚ := RingHom.ext_rat f (RingHom.id ℚ)
  exact DFunLike.congr_fun hf x

-- Part 4b: the substitution `t ↦ t + c t^k` modulo `(p, t^(k+1))`

theorem foldl_conv (f g : ℕ → ℤ) (n : ℕ) : ∀ m : ℕ,
    (List.range m).foldl (fun acc i => acc + f i * g (n - i)) 0
      = ∑ i ∈ Finset.range m, f i * g (n - i)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_conv f g n m, Finset.sum_range_succ]
    simp

theorem cS_eq (p k : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ((seriesSubst p k c f k : ℤ) : ZMod p) = (f k : ZMod p) + (c : ZMod p) * (f 1 : ZMod p) := by
  unfold seriesSubst
  rw [if_pos rfl, ZMod.intCast_mod, Int.cast_add, Int.cast_mul]

theorem cS_ne (p k : ℕ) (c : ℤ) (f : ℕ → ℤ) (n : ℕ) (h : n ≠ k) :
    ((seriesSubst p k c f n : ℤ) : ZMod p) = (f n : ZMod p) := by
  unfold seriesSubst
  rw [if_neg h, ZMod.intCast_mod]

theorem cA (p : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    ((seriesAdd p f g n : ℤ) : ZMod p) = (f n : ZMod p) + (g n : ZMod p) := by
  unfold seriesAdd
  rw [ZMod.intCast_mod, Int.cast_add]

theorem cM (p : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    ((seriesMul p f g n : ℤ) : ZMod p)
      = ∑ i ∈ Finset.range (n + 1), (f i : ZMod p) * (g (n - i) : ZMod p) := by
  unfold seriesMul
  rw [ZMod.intCast_mod, foldl_conv f g n (n + 1), Int.cast_sum]
  simp only [Int.cast_mul]

theorem cSif (p k : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    ((seriesSubst p k 1 f i : ℤ) : ZMod p)
      = if i = k then (f k : ZMod p) + (f 1 : ZMod p) else (f i : ZMod p) := by
  by_cases hi : i = k
  · rw [if_pos hi, hi, cS_eq]
    simp
  · rw [if_neg hi, cS_ne _ _ _ _ _ hi]

theorem convA {R : Type*} [CommRing R] (F G F' G' : ℕ → R) (k : ℕ) (hk : 2 ≤ k)
    (hF : ∀ i, F' i = if i = k then F k + F 1 else F i)
    (hG : ∀ i, G' i = if i = k then G k + G 1 else G i) :
    (∀ n, n < k → ∑ i ∈ Finset.range (n + 1), F' i * G' (n - i)
        = ∑ i ∈ Finset.range (n + 1), F i * G (n - i)) ∧
    ∑ i ∈ Finset.range (k + 1), F' i * G' (k - i)
      = ∑ i ∈ Finset.range (k + 1), F i * G (k - i) + (F 0 * G 1 + F 1 * G 0) := by
  constructor
  · intro n hn
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    rw [hF, hG, if_neg (show i ≠ k by omega), if_neg (show n - i ≠ k by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
    have split3 : ∀ h : ℕ → R, ∑ i ∈ Finset.range (m + 1 + 1 + 1), h i
        = h 0 + ∑ i ∈ Finset.range (m + 1), h (i + 1) + h (m + 1 + 1) := by
      intro h
      rw [Finset.sum_range_succ h (m + 1 + 1), Finset.sum_range_succ' h (m + 1)]
      ring
    have eL : ∑ i ∈ Finset.range (m + 1 + 1 + 1), F' i * G' (m + 1 + 1 - i)
        = F' 0 * G' (m + 1 + 1 - 0)
          + ∑ i ∈ Finset.range (m + 1), F' (i + 1) * G' (m + 1 + 1 - (i + 1))
          + F' (m + 1 + 1) * G' (m + 1 + 1 - (m + 1 + 1)) :=
      split3 (fun i => F' i * G' (m + 1 + 1 - i))
    have eR : ∑ i ∈ Finset.range (m + 1 + 1 + 1), F i * G (m + 1 + 1 - i)
        = F 0 * G (m + 1 + 1 - 0)
          + ∑ i ∈ Finset.range (m + 1), F (i + 1) * G (m + 1 + 1 - (i + 1))
          + F (m + 1 + 1) * G (m + 1 + 1 - (m + 1 + 1)) :=
      split3 (fun i => F i * G (m + 1 + 1 - i))
    have mid : ∑ i ∈ Finset.range (m + 1), F' (i + 1) * G' (m + 1 + 1 - (i + 1))
        = ∑ i ∈ Finset.range (m + 1), F (i + 1) * G (m + 1 + 1 - (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      rw [hF, hG, if_neg (show i + 1 ≠ m + 1 + 1 by omega),
        if_neg (show m + 1 + 1 - (i + 1) ≠ m + 1 + 1 by omega)]
    have h0 : (0 : ℕ) ≠ m + 1 + 1 := by omega
    rw [eL, eR, mid, Nat.sub_zero, Nat.sub_self, hF 0, hG (m + 1 + 1), hF (m + 1 + 1), hG 0,
      if_neg h0, if_neg h0, if_pos rfl, if_pos rfl]
    ring

theorem subst_add (p k : ℕ) (f g : ℕ → ℤ) :
    SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesAdd p f g))
      (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g)) := by
  intro n _
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  by_cases h : n = k
  · subst h
    simp only [cS_eq, cA]
    ring
  · rw [cS_ne _ _ _ _ _ h, cA, cA, cS_ne _ _ _ _ _ h, cS_ne _ _ _ _ _ h]

theorem subst_mul (p k : ℕ) (hk : 2 ≤ k) (f g : ℕ → ℤ) :
    SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesMul p f g))
      (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g)) := by
  intro n hn
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  obtain ⟨h1, h2⟩ := convA (fun i => (f i : ZMod p)) (fun i => (g i : ZMod p))
    (fun i => ((seriesSubst p k 1 f i : ℤ) : ZMod p))
    (fun i => ((seriesSubst p k 1 g i : ℤ) : ZMod p)) k hk
    (fun i => cSif p k f i) (fun i => cSif p k g i)
  rw [cM p (seriesSubst p k 1 f) (seriesSubst p k 1 g) n]
  by_cases h : n = k
  · subst h
    have e1 : ∑ i ∈ Finset.range (1 + 1), (f i : ZMod p) * (g (1 - i) : ZMod p)
        = (f 0 : ZMod p) * (g 1 : ZMod p) + (f 1 : ZMod p) * (g 0 : ZMod p) := by
      simp [Finset.sum_range_succ]
    rw [cS_eq, cM, cM, e1]
    linear_combination (-1 : ZMod p) * h2
  · rw [cS_ne _ _ _ _ _ h, cM]
    exact (h1 n (by omega)).symm

theorem subst_inv (p k : ℕ) (hk : 2 ≤ k) (c : ℤ) (f : ℕ → ℤ) :
    SeriesEqMod p (k + 1) (seriesSubst p k (-c) (seriesSubst p k c f)) f := by
  intro n _
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  have h1 : (1 : ℕ) ≠ k := by omega
  by_cases h : n = k
  · subst h
    rw [cS_eq, cS_eq, cS_ne _ _ _ _ _ h1, Int.cast_neg]
    ring
  · rw [cS_ne _ _ _ _ _ h, cS_ne _ _ _ _ _ h]

theorem subst_low (p k : ℕ) (f : ℕ → ℤ) : SeriesEqMod p k (seriesSubst p k 1 f) f := by
  intro n hn
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  exact cS_ne p k 1 f n (Nat.ne_of_lt hn)

theorem subst_T (p k : ℕ) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT := by
  intro h
  have h1 := h k (Nat.lt_succ_self k)
  have hk1 : k ≠ 1 := by omega
  have eT : seriesT k = 0 := by simp [seriesT, hk1]
  have eT1 : seriesT 1 = 1 := by simp [seriesT]
  have eS : seriesSubst p k 1 seriesT k = 1 % (p : ℤ) := by
    simp [seriesSubst, seriesT, hk1]
  have e1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  rw [eS, eT, Int.emod_emod_of_dvd _ (dvd_refl _), Int.zero_emod, e1] at h1
  exact one_ne_zero h1

theorem p4b : ∀ p k : Nat, 2 ≤ p → 2 ≤ k →
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesAdd p f g))
          (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesMul p f g))
          (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f : Nat → Int,
        SeriesEqMod p (k + 1) (seriesSubst p k (-1) (seriesSubst p k 1 f)) f ∧
        SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesSubst p k (-1) f)) f) ∧
      (∀ f : Nat → Int, SeriesEqMod p k (seriesSubst p k 1 f) f) ∧
      ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT := by
  intro p k hp hk
  refine ⟨subst_add p k, subst_mul p k hk, fun f => ⟨subst_inv p k hk 1 f, ?_⟩,
    subst_low p k, subst_T p k hp hk⟩
  have h := subst_inv p k hk (-1) f
  rwa [neg_neg] at h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_353169.main :=
  ⟨Sol.p1, Sol.p2, Sol.spMem, Sol.spLen, Sol.gap1, Sol.gap2, Sol.rat_rigid, Sol.p4b⟩
