import OMAStatements.S_mo_317060
import Mathlib

namespace Sol

open OMA.S_mo_317060

theorem quadDisc_eq (t n : Int) : quadDisc t n = t * t - 4 * n := by
  simp only [quadDisc, det2, quadTr, quadMul]
  ring

theorem quadElemDisc_eq (t n u y : Int) :
    quadElemDisc t n (u, y) = y * y * quadDisc t n := by
  rw [quadDisc_eq]
  simp only [quadElemDisc, det2, quadTr, quadMul]
  ring

theorem one_le_sq (y : Int) (hy : y ≠ 0) : 1 ≤ y * y := by
  have h := mul_self_pos.mpr hy
  linarith

theorem sumFin_one : ∀ (N : Nat) (ι : Fin N → Int), (∀ k, ι k = 1) → sumFin ι = (N : Int)
  | 0, _, _ => rfl
  | N + 1, ι, h => by
    have ih := sumFin_one N (fun i => ι i.castSucc) (fun k => h k.castSucc)
    simp only [sumFin]
    rw [ih, h]
    omega

theorem cmul_comm (a b c d : Int) (x y : CubicElem) :
    cubicMul a b c d x y = cubicMul a b c d y x := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  simp only [cubicMul]
  congr 1 <;> ring

theorem cmul_assoc (a b c d : Int) (x y z : CubicElem) :
    cubicMul a b c d (cubicMul a b c d x y) z = cubicMul a b c d x (cubicMul a b c d y z) := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  obtain ⟨z0, z1, z2⟩ := z
  simp only [cubicMul]
  congr 1 <;> ring

theorem cmul_one (a b c d : Int) (x : CubicElem) : cubicMul a b c d ⟨1, 0, 0⟩ x = x := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cubicMul]
  congr 1 <;> ring

theorem cmul_add (a b c d : Int) (x y z : CubicElem) :
    cubicMul a b c d x (cubicAdd y z) =
      cubicAdd (cubicMul a b c d x y) (cubicMul a b c d x z) := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  obtain ⟨z0, z1, z2⟩ := z
  simp only [cubicMul, cubicAdd]
  congr 1 <;> ring

theorem ctr (a b c d : Int) (x : CubicElem) :
    cubicTr a b c d x = 3 * x.c0 + b * x.c1 - c * x.c2 := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cubicTr, cubicMul]
  ring

theorem cdisc (a b c d : Int) :
    cubicDisc a b c d =
      b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
        - 27 * a * a * d * d + 18 * a * b * c * d := by
  simp only [cubicDisc, det3, ctr, cubicMul]
  ring

set_option maxHeartbeats 2000000 in
theorem celem (a b c d u x y : Int) :
    cubicElemDisc a b c d ⟨u, x, y⟩ =
      cubicIndex a b c d x y * cubicIndex a b c d x y * cubicDisc a b c d := by
  rw [cdisc]
  simp only [cubicElemDisc, det3, ctr, cubicMul, cubicIndex]
  ring

theorem two_dvd_xy (x y : Int) : (2 : Int) ∣ x * y * (x - y) := by
  rw [← even_iff_two_dvd, Int.even_mul, Int.even_mul, Int.even_sub]
  tauto

theorem idx10 (a b c d : Int) : cubicIndex a b c d 1 0 = a := by
  unfold cubicIndex; ring

theorem idx01 (a b c d : Int) : cubicIndex a b c d 0 1 = d := by
  unfold cubicIndex; ring

theorem idx11 (a b c d : Int) : cubicIndex a b c d 1 1 = a + b + c + d := by
  unfold cubicIndex; ring

theorem idx1m (a b c d : Int) : cubicIndex a b c d 1 (-1) = a - b + c - d := by
  unfold cubicIndex; ring

theorem two_dvd_iff (a b c d : Int) :
    (∀ x y : Int, 2 ∣ cubicIndex a b c d x y) ↔ (2 ∣ a ∧ 2 ∣ d ∧ 2 ∣ (b + c)) := by
  constructor
  · intro h
    have ha : (2 : Int) ∣ a := by rw [← idx10 a b c d]; exact h 1 0
    have hd : (2 : Int) ∣ d := by rw [← idx01 a b c d]; exact h 0 1
    have h11 : (2 : Int) ∣ a + b + c + d := by rw [← idx11 a b c d]; exact h 1 1
    refine ⟨ha, hd, ?_⟩
    have e : b + c = (a + b + c + d) - a - d := by ring
    rw [e]
    exact dvd_sub (dvd_sub h11 ha) hd
  · rintro ⟨⟨a', ha⟩, ⟨d', hd⟩, ⟨e, he⟩⟩ x y
    obtain ⟨k, hk⟩ := two_dvd_xy x y
    refine ⟨a' * x ^ 3 + e * x * y ^ 2 + d' * y ^ 3 + b * k, ?_⟩
    unfold cubicIndex
    linear_combination x ^ 3 * ha + y ^ 3 * hd + x * y ^ 2 * he + b * hk

theorem four_le (a b c d : Int) (ha : 2 ∣ a) (hd : 2 ∣ d) (hbc : 2 ∣ (b + c))
    (x y : Int) (hI : cubicIndex a b c d x y ≠ 0) :
    4 ≤ cubicIndex a b c d x y * cubicIndex a b c d x y := by
  obtain ⟨m, hm⟩ := (two_dvd_iff a b c d).mpr ⟨ha, hd, hbc⟩ x y
  rw [hm]
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hI (by rw [hm, mul_zero])
  have h := mul_self_pos.mpr hm0
  nlinarith

theorem odd_dvd (a b c d p : Int) (hp : ∀ z : Int, p ∣ 2 * z → p ∣ z)
    (h : ∀ x y : Int, p ∣ cubicIndex a b c d x y) :
    p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d := by
  have ha : p ∣ a := by rw [← idx10 a b c d]; exact h 1 0
  have hd : p ∣ d := by rw [← idx01 a b c d]; exact h 0 1
  have h11 : p ∣ a + b + c + d := by rw [← idx11 a b c d]; exact h 1 1
  have h1m : p ∣ a - b + c - d := by rw [← idx1m a b c d]; exact h 1 (-1)
  have hb : p ∣ b := by
    apply hp
    have e : 2 * b = (a + b + c + d) - (a - b + c - d) - 2 * d := by ring
    rw [e]
    exact dvd_sub (dvd_sub h11 h1m) (dvd_mul_of_dvd_right hd 2)
  have hc : p ∣ c := by
    apply hp
    have e : 2 * c = (a + b + c + d) + (a - b + c - d) - 2 * a := by ring
    rw [e]
    exact dvd_sub (dvd_add h11 h1m) (dvd_mul_of_dvd_right ha 2)
  exact ⟨ha, hb, hc, hd⟩

theorem sq_dvd_23 (m : Int) (h : m * m ∣ cubicDisc 1 0 (-1) 1) : m = 1 ∨ m = -1 := by
  have e : cubicDisc 1 0 (-1) 1 = -23 := by rw [cdisc]; norm_num
  rw [e] at h
  have h' : m * m ∣ 23 := dvd_neg.mp h
  have hle : m * m ≤ 23 := Int.le_of_dvd (by norm_num) h'
  have h1 : m ≤ 4 := by nlinarith
  have h2 : -4 ≤ m := by nlinarith
  clear h e
  interval_cases m <;> revert h' <;> norm_num

theorem sq_dvd_503 (m : Int) (h : m * m ∣ cubicDisc 2 1 (-1) 2) : m = 1 ∨ m = -1 := by
  have e : cubicDisc 2 1 (-1) 2 = -503 := by rw [cdisc]; norm_num
  rw [e] at h
  have h' : m * m ∣ 503 := dvd_neg.mp h
  have hle : m * m ≤ 503 := Int.le_of_dvd (by norm_num) h'
  have h1 : m ≤ 22 := by nlinarith
  have h2 : -22 ≤ m := by nlinarith
  clear h e
  interval_cases m <;> revert h' <;> norm_num

theorem minIndex1 : IsMinIndexCubic 1 0 (-1) 1 1 := by
  refine ⟨fun x y hI => one_le_sq _ hI, 1, 0, ?_, ?_⟩
  · unfold cubicIndex; norm_num
  · unfold cubicIndex; norm_num

theorem minIndex2 : IsMinIndexCubic 2 1 (-1) 2 4 := by
  refine ⟨fun x y hI => four_le 2 1 (-1) 2 (by norm_num) (by norm_num) (by norm_num) x y hI,
    1, 0, ?_, ?_⟩
  · unfold cubicIndex; norm_num
  · unfold cubicIndex; norm_num

theorem sumFin_bound : ∀ (N : Nat) (ι : Fin N → Int) (hasCid2 : Fin N → Bool),
    (∀ k, 1 ≤ ι k) → (∀ k, hasCid2 k = true → 4 ≤ ι k) →
    (N : Int) + 3 * sumFin (fun k => if hasCid2 k = true then 1 else 0) ≤ sumFin ι
  | 0, ι, hc, _, _ => by simp [sumFin]
  | N + 1, ι, hc, h1, h4 => by
    have ih := sumFin_bound N (fun i => ι i.castSucc) (fun i => hc i.castSucc)
      (fun k => h1 k.castSucc) (fun k hk => h4 k.castSucc hk)
    have hl1 := h1 ⟨N, Nat.lt_succ_self N⟩
    have hl4 := h4 ⟨N, Nat.lt_succ_self N⟩
    have hcast : ((N + 1 : Nat) : Int) = (N : Int) + 1 := Nat.cast_succ N
    simp only [sumFin]
    rw [hcast]
    by_cases hh : hc ⟨N, Nat.lt_succ_self N⟩ = true
    · rw [if_pos hh]
      have := hl4 hh
      linarith
    · rw [if_neg hh]
      linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_317060.main := by
  refine ⟨fun t n => ⟨Sol.quadDisc_eq t n, fun u y => Sol.quadElemDisc_eq t n u y,
      fun y hy => Sol.one_le_sq y hy, ?_⟩, Sol.sumFin_one, fun a b c d => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a b c d => ⟨Sol.two_dvd_iff a b c d, Sol.four_le a b c d,
      fun p hp h => Sol.odd_dvd a b c d p hp h⟩,
    ⟨⟨?_, Sol.sq_dvd_23, Sol.minIndex1⟩, ⟨?_, Sol.sq_dvd_503, Sol.minIndex2⟩, Sol.sumFin_bound⟩⟩
  · rw [Sol.quadElemDisc_eq]
    ring
  · exact fun x y => Sol.cmul_comm a b c d x y
  · exact fun x y z => Sol.cmul_assoc a b c d x y z
  · exact fun x => Sol.cmul_one a b c d x
  · exact fun x y z => Sol.cmul_add a b c d x y z
  · exact Sol.cdisc a b c d
  · exact fun u x y => Sol.celem a b c d u x y
  · rw [Sol.cdisc]; norm_num
  · rw [Sol.cdisc]; norm_num
