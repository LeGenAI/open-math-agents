import OMAStatements.S_mo_301959
import Mathlib

namespace Sol

open OMA.S_mo_301959

/-! Counting lists as finite sums -/

theorem len_filter_range (m : ℕ) (b : ℕ → Bool) :
    ((List.range m).filter b).length = ∑ x ∈ Finset.range m, if b x = true then 1 else 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show List.range (k + 1) = List.range k ++ [k] from List.range_succ,
      List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : b k <;> simp [List.filter_cons, h]

theorem len_flatMap_range (m n : ℕ) (b : ℕ → ℕ → Bool) :
    ((List.range m).flatMap (fun x => (List.range n).filter (b x))).length =
      ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range n, if b x y = true then 1 else 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show List.range (k + 1) = List.range k ++ [k] from List.range_succ,
      List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact len_filter_range n (b k)

theorem sum_range_mul (p q : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ Finset.range (p * q), g x =
      ∑ x0 ∈ Finset.range p, ∑ x1 ∈ Finset.range q, g (x0 + p * x1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x0 _
    rw [Finset.sum_range_succ, add_comm (p * k) x0]

theorem upc_eq (f : UniPoly) (m : ℕ) :
    uniPointCount f m =
      ∑ x ∈ Finset.range m, if evalUni f (x : ℤ) % (m : ℤ) = 0 then 1 else 0 := by
  unfold uniPointCount
  rw [len_filter_range]
  simp only [Int.ofNat_eq_coe, decide_eq_true_eq]

theorem g2_eq (f : UniPoly) (p : ℕ) :
    greenberg2UniCount f p =
      ∑ x0 ∈ Finset.range p, ∑ x1 ∈ Finset.range p,
        if (evalUni f (x0 : ℤ) % (p : ℤ) = 0 ∧
          (evalUni f (x0 : ℤ) / (p : ℤ) + evalUni (derivUni f) (x0 : ℤ) * (x1 : ℤ)) % (p : ℤ) = 0)
        then 1 else 0 := by
  unfold greenberg2UniCount
  rw [len_flatMap_range]
  simp only [Int.ofNat_eq_coe, decide_eq_true_eq]

theorem bpc_eq (F : BiPoly) (m : ℕ) :
    biPointCount F m =
      ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m,
        if evalBi F (x : ℤ) (y : ℤ) % (m : ℤ) = 0 then 1 else 0 := by
  unfold biPointCount
  rw [len_flatMap_range]
  simp only [Int.ofNat_eq_coe, decide_eq_true_eq]

/-! Derivatives and Taylor expansions -/

theorem evalUni_derivAux (x : ℤ) (cs : UniPoly) : ∀ k : ℕ,
    evalUni (derivUniAux k cs) x = (k : ℤ) * evalUni cs x + x * evalUni (derivUni cs) x := by
  induction cs with
  | nil => intro k; simp [derivUniAux, derivUni, evalUni]
  | cons c cs ih =>
    intro k
    rw [show derivUniAux k (c :: cs) = (Int.ofNat k * c) :: derivUniAux (k + 1) cs from rfl,
      show derivUni (c :: cs) = derivUniAux 1 cs from rfl]
    simp only [evalUni]
    rw [ih (k + 1), ih 1]
    simp only [Int.ofNat_eq_coe]
    push_cast
    ring

theorem evalUni_deriv_cons (x c : ℤ) (cs : UniPoly) :
    evalUni (derivUni (c :: cs)) x = evalUni cs x + x * evalUni (derivUni cs) x := by
  rw [show derivUni (c :: cs) = derivUniAux 1 cs from rfl, evalUni_derivAux]
  simp

theorem taylorUni (f : UniPoly) (x h : ℤ) :
    ∃ r : ℤ, evalUni f (x + h) = evalUni f x + h * evalUni (derivUni f) x + h * h * r := by
  induction f with
  | nil => exact ⟨0, by simp [evalUni, derivUni]⟩
  | cons c cs ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨evalUni (derivUni cs) x + (x + h) * r, ?_⟩
    rw [evalUni_deriv_cons]
    simp only [evalUni]
    rw [hr]
    ring

theorem taylor_mod (f : UniPoly) (P x0 x1 : ℤ) :
    evalUni f (x0 + P * x1) % (P * P) =
      (evalUni f x0 + P * (evalUni (derivUni f) x0 * x1)) % (P * P) := by
  obtain ⟨r, hr⟩ := taylorUni f x0 (P * x1)
  rw [hr, show evalUni f x0 + P * x1 * evalUni (derivUni f) x0 + P * x1 * (P * x1) * r =
      (evalUni f x0 + P * (evalUni (derivUni f) x0 * x1)) + (P * P) * (x1 * x1 * r) by ring,
    Int.add_mul_emod_self_left]

theorem taylor_stmt (p : ℕ) (f : UniPoly) (x0 x1 : ℤ) :
    evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
      (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p) := by
  have h := taylor_mod f (p : ℤ) x0 x1
  simp only [Int.ofNat_eq_coe, Nat.cast_mul]
  exact h

theorem evalUni_map_mul (k : ℤ) (g : UniPoly) (x : ℤ) :
    evalUni (g.map (fun c => k * c)) x = k * evalUni g x := by
  induction g with
  | nil => simp [evalUni]
  | cons c cs ih =>
    simp only [List.map_cons, evalUni, ih]
    ring

theorem evalBi_derivYAux (x y : ℤ) (gs : BiPoly) : ∀ k : ℕ,
    evalBi (derivBiYAux k gs) x y = (k : ℤ) * evalBi gs x y + y * evalBi (derivBiY gs) x y := by
  induction gs with
  | nil => intro k; simp [derivBiYAux, derivBiY, evalBi]
  | cons g gs ih =>
    intro k
    rw [show derivBiYAux k (g :: gs) =
        (g.map (fun c => Int.ofNat k * c)) :: derivBiYAux (k + 1) gs from rfl,
      show derivBiY (g :: gs) = derivBiYAux 1 gs from rfl]
    simp only [evalBi]
    rw [ih (k + 1), ih 1, evalUni_map_mul]
    simp only [Int.ofNat_eq_coe]
    push_cast
    ring

theorem evalBi_derivY_cons (x y : ℤ) (g : UniPoly) (gs : BiPoly) :
    evalBi (derivBiY (g :: gs)) x y = evalBi gs x y + y * evalBi (derivBiY gs) x y := by
  rw [show derivBiY (g :: gs) = derivBiYAux 1 gs from rfl, evalBi_derivYAux]
  simp

theorem taylorBi (F : BiPoly) (x y P a b : ℤ) :
    ∃ r : ℤ, evalBi F (x + P * a) (y + P * b) =
      evalBi F x y + P * (a * evalBi (derivBiX F) x y + b * evalBi (derivBiY F) x y) +
        P * P * r := by
  induction F with
  | nil => exact ⟨0, by simp [evalBi, derivBiX, derivBiY]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := taylorUni g x (P * a)
    refine ⟨a * a * s + y * r +
      b * (a * evalBi (derivBiX gs) x y + b * evalBi (derivBiY gs) x y) + P * b * r, ?_⟩
    rw [evalBi_derivY_cons, show derivBiX (g :: gs) = derivUni g :: derivBiX gs from rfl]
    simp only [evalBi]
    rw [hs, hr]
    ring

/-! Arithmetic modulo `p` and `p * p` -/

theorem key_split (P v d : ℤ) (hP : P ≠ 0) :
    (v + P * d) % (P * P) = 0 ↔ (v % P = 0 ∧ (v / P + d) % P = 0) := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    have h1 : P ∣ v := by
      have h0 : P ∣ v + P * d := (dvd_mul_right P P).trans h
      exact (dvd_add_left (dvd_mul_right P d)).mp h0
    refine ⟨h1, ?_⟩
    have hv : P * (v / P) = v := Int.mul_ediv_cancel' h1
    have h2 : P * P ∣ P * (v / P + d) := by
      have e : P * (v / P + d) = v + P * d := by rw [mul_add, hv]
      rw [e]
      exact h
    exact (mul_dvd_mul_iff_left hP).mp h2
  · rintro ⟨h1, h2⟩
    have hv : P * (v / P) = v := Int.mul_ediv_cancel' h1
    have e : v + P * d = P * (v / P + d) := by rw [mul_add, hv]
    rw [e]
    exact mul_dvd_mul_left P h2

theorem lin_count (p : ℕ) (hp : p.Prime) (c d : ℤ) (hd : d % (p : ℤ) ≠ 0) :
    ∑ x1 ∈ Finset.range p, (if (c + d * (x1 : ℤ)) % (p : ℤ) = 0 then 1 else 0) = 1 := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hd' : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    exact hd
  have hinv : (d : ZMod p) * (d : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hd'
  have key : ∀ x1 ∈ Finset.range p, ((c + d * (x1 : ℤ)) % (p : ℤ) = 0 ↔
      x1 = (-(c : ZMod p) * (d : ZMod p)⁻¹).val) := by
    intro x1 hx1
    have hx1' : x1 < p := Finset.mem_range.mp hx1
    rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h
      have hx : (x1 : ZMod p) = -(c : ZMod p) * (d : ZMod p)⁻¹ := by
        linear_combination (d : ZMod p)⁻¹ * h - (x1 : ZMod p) * hinv
      rw [← hx, ZMod.val_natCast, Nat.mod_eq_of_lt hx1']
    · intro h
      have hx : (x1 : ZMod p) = -(c : ZMod p) * (d : ZMod p)⁻¹ := by
        rw [h, ZMod.natCast_zmod_val]
      rw [hx]
      linear_combination (-(c : ZMod p)) * hinv
  calc ∑ x1 ∈ Finset.range p, (if (c + d * (x1 : ℤ)) % (p : ℤ) = 0 then 1 else 0)
      = ∑ x1 ∈ Finset.range p,
          (if x1 = (-(c : ZMod p) * (d : ZMod p)⁻¹).val then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x1 hx1
        simp only [key x1 hx1]
    _ = 1 := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (ZMod.val_lt _))]

theorem lin_count2 (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (hbc : b % (p : ℤ) ≠ 0 ∨ c % (p : ℤ) ≠ 0) :
    ∑ x1 ∈ Finset.range p, ∑ y1 ∈ Finset.range p,
      (if (a + ((x1 : ℤ) * b + (y1 : ℤ) * c)) % (p : ℤ) = 0 then 1 else 0) = p := by
  rcases hbc with hb | hc
  · rw [Finset.sum_comm]
    calc _ = ∑ y1 ∈ Finset.range p, 1 := by
          apply Finset.sum_congr rfl
          intro y1 _
          refine Eq.trans ?_ (lin_count p hp (a + (y1 : ℤ) * c) b hb)
          apply Finset.sum_congr rfl
          intro x1 _
          rw [show a + ((x1 : ℤ) * b + (y1 : ℤ) * c) = a + (y1 : ℤ) * c + b * (x1 : ℤ) by ring]
      _ = p := by simp
  · calc _ = ∑ x1 ∈ Finset.range p, 1 := by
          apply Finset.sum_congr rfl
          intro x1 _
          refine Eq.trans ?_ (lin_count p hp (a + (x1 : ℤ) * b) c hc)
          apply Finset.sum_congr rfl
          intro y1 _
          rw [show a + ((x1 : ℤ) * b + (y1 : ℤ) * c) = a + (x1 : ℤ) * b + c * (y1 : ℤ) by ring]
      _ = p := by simp

/-! Part 1 and Part 2 -/

theorem fiber (p : ℕ) : sameSpecialFiber p polyX2 (polyX2SubP p) := by
  simp [sameSpecialFiber, modUniPoly, polyX2, polyX2SubP]

theorem sq_dvd_iff (p n x : ℕ) (hp : p.Prime) : p ^ n ∣ x * x ↔ p ^ (n - n / 2) ∣ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hx0 : x ≠ 0 := hx.ne'
    rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hx0 hx0),
      hp.pow_dvd_iff_le_factorization hx0, Nat.factorization_mul hx0 hx0, Finsupp.add_apply]
    omega

theorem sq_count (p n : ℕ) (hp : p.Prime) : uniPointCount polyX2 (p ^ n) = p ^ (n / 2) := by
  rw [upc_eq]
  have hcond : ∀ x : ℕ, (evalUni polyX2 (x : ℤ) % ((p ^ n : ℕ) : ℤ) = 0) ↔
      p ^ (n - n / 2) ∣ x := by
    intro x
    have e : evalUni polyX2 (x : ℤ) = ((x * x : ℕ) : ℤ) := by
      simp only [evalUni, polyX2]
      push_cast
      ring
    rw [e, ← Int.dvd_iff_emod_eq_zero, Int.natCast_dvd_natCast]
    exact sq_dvd_iff p n x hp
  simp only [hcond]
  have hsplit : p ^ n = p ^ (n - n / 2) * p ^ (n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < p ^ (n - n / 2) := pow_pos hp.pos _
  rw [hsplit, sum_range_mul, Finset.sum_comm]
  have hone : ∀ x1 ∈ Finset.range (p ^ (n / 2)),
      (∑ x0 ∈ Finset.range (p ^ (n - n / 2)),
        (if p ^ (n - n / 2) ∣ x0 + p ^ (n - n / 2) * x1 then 1 else 0)) = 1 := by
    intro x1 _
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b hb hb0
      refine if_neg ?_
      intro hdvd
      have hb' : p ^ (n - n / 2) ∣ b := (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).mp hdvd
      exact hb0 (Nat.eq_zero_of_dvd_of_lt hb' (Finset.mem_range.mp hb))
    · intro h
      exact absurd (Finset.mem_range.mpr hpos) h
  calc _ = ∑ x1 ∈ Finset.range (p ^ (n / 2)), 1 := Finset.sum_congr rfl hone
    _ = p ^ (n / 2) := by simp

theorem nonsq_count (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) :
    uniPointCount (polyX2SubP p) (p ^ n) = 0 := by
  rw [upc_eq]
  apply Finset.sum_eq_zero
  intro x _
  refine if_neg ?_
  intro h
  have e : evalUni (polyX2SubP p) (x : ℤ) = (x : ℤ) * x - p := by
    simp only [evalUni, polyX2SubP, Int.ofNat_eq_coe]
    ring
  rw [e, ← Int.dvd_iff_emod_eq_zero] at h
  have hpp : (p : ℤ) * p ∣ (x : ℤ) * x - p := by
    refine dvd_trans ?_ h
    rw [Nat.cast_pow, ← pow_two]
    exact pow_dvd_pow _ hn
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ (x : ℤ) * x := by
    have h0 : (p : ℤ) ∣ (x : ℤ) * x - p := (dvd_mul_right _ _).trans hpp
    have h0' := dvd_add h0 (dvd_refl (p : ℤ))
    rwa [sub_add_cancel] at h0'
  have h2 : (p : ℤ) ∣ x := by
    rcases hpr.dvd_or_dvd h1 with h3 | h3 <;> exact h3
  obtain ⟨t, ht⟩ := h2
  have h3 : (p : ℤ) * p ∣ (p : ℤ) * p * (t * t) := dvd_mul_right _ _
  have h4 : (p : ℤ) * p ∣ (p : ℤ) * 1 := by
    have e2 : (p : ℤ) * 1 = (p : ℤ) * p * (t * t) - ((x : ℤ) * x - p) := by
      rw [ht]
      ring
    rw [e2]
    exact dvd_sub h3 hpp
  have h5 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hpr.ne_zero).mp h4
  exact hpr.not_dvd_one h5

theorem nogo (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) (L : UniPoly → ℤ)
    (hL : ∀ f g : UniPoly, sameSpecialFiber p f g → L f = L g) :
    ¬ (∀ f : UniPoly, L f = Int.ofNat (uniPointCount f (p ^ n))) := by
  intro h
  have e := hL _ _ (fiber p)
  rw [h, h, sq_count p n hp, nonsq_count p n hp hn] at e
  have h0 : p ^ (n / 2) = 0 := Int.ofNat.inj e
  exact absurd h0 (pow_pos hp.pos _).ne'

/-! Part 3 and Part 4 -/

theorem count_p2 (f : UniPoly) (p : ℕ) (hp : 1 ≤ p) :
    uniPointCount f (p ^ 2) = greenberg2UniCount f p := by
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [upc_eq, g2_eq, show p ^ 2 = p * p by ring, sum_range_mul]
  apply Finset.sum_congr rfl
  intro x0 _
  apply Finset.sum_congr rfl
  intro x1 _
  push_cast
  rw [taylor_mod]
  simp only [key_split _ _ _ hP]

theorem smooth_uni (f : UniPoly) (p : ℕ) (hp : p.Prime) (hs : isSmoothUniModP f p) :
    uniPointCount f (p ^ 2) = uniPointCount f p := by
  rw [count_p2 f p hp.one_lt.le, g2_eq, upc_eq]
  apply Finset.sum_congr rfl
  intro x0 hx0
  by_cases hv : evalUni f (x0 : ℤ) % (p : ℤ) = 0
  · rw [if_pos hv]
    simp only [and_iff_right hv]
    exact lin_count p hp _ _ (hs x0 (Finset.mem_range.mp hx0) hv)
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x1 _
    exact if_neg (fun h => hv h.1)

theorem smooth_bi (F : BiPoly) (p : ℕ) (hp : p.Prime) (hs : isSmoothBiModP F p) :
    biPointCount F (p ^ 2) = p * biPointCount F p := by
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [bpc_eq, bpc_eq, show p ^ 2 = p * p by ring]
  simp_rw [sum_range_mul p p]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x0 hx0
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y0 hy0
  have conv : ∀ x1 y1 : ℕ,
      (evalBi F ((x0 + p * x1 : ℕ) : ℤ) ((y0 + p * y1 : ℕ) : ℤ) % ((p * p : ℕ) : ℤ) = 0) ↔
      (evalBi F (x0 : ℤ) (y0 : ℤ) % (p : ℤ) = 0 ∧
        (evalBi F (x0 : ℤ) (y0 : ℤ) / (p : ℤ) +
          ((x1 : ℤ) * evalBi (derivBiX F) (x0 : ℤ) (y0 : ℤ) +
            (y1 : ℤ) * evalBi (derivBiY F) (x0 : ℤ) (y0 : ℤ))) % (p : ℤ) = 0) := by
    intro x1 y1
    obtain ⟨r, hr⟩ := taylorBi F (x0 : ℤ) (y0 : ℤ) (p : ℤ) (x1 : ℤ) (y1 : ℤ)
    push_cast
    rw [hr, Int.add_mul_emod_self_left, key_split _ _ _ hP]
  simp only [conv]
  by_cases hv : evalBi F (x0 : ℤ) (y0 : ℤ) % (p : ℤ) = 0
  · rw [if_pos hv, mul_one]
    simp only [and_iff_right hv]
    exact lin_count2 p hp _ _ _
      (hs x0 y0 (Finset.mem_range.mp hx0) (Finset.mem_range.mp hy0) hv)
  · rw [if_neg hv, mul_zero]
    apply Finset.sum_eq_zero
    intro x1 _
    apply Finset.sum_eq_zero
    intro y1 _
    exact if_neg (fun h => hv h.1)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_301959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    have hp' : p.Prime := Nat.prime_def.mpr hp
    exact ⟨Sol.fiber p, Sol.sq_count p n hp', Sol.nonsq_count p n hp' hn⟩
  · intro p n hp hn L hL
    exact Sol.nogo p n (Nat.prime_def.mpr hp) hn L hL
  · intro p f hp
    exact ⟨fun x0 x1 => Sol.taylor_stmt p f x0 x1, Sol.count_p2 f p hp⟩
  · intro p hp
    have hp' : p.Prime := Nat.prime_def.mpr hp
    exact ⟨fun f hs => Sol.smooth_uni f p hp' hs, fun F hs => Sol.smooth_bi F p hp' hs⟩
