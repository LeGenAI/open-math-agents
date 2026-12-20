import OMAStatements.S_mo_250958

namespace Sol

open OMA.S_mo_250958

variable {G : Type} [Group G]

theorem bit_central (z : G) (hz : ∀ g, z * g = g * z) (b : Bool) (g : G) :
    bit z b * g = g * bit z b := by
  cases b
  · show (1 : G) * g = g * 1
    rw [one_mul, mul_one]
  · exact hz g

theorem bit_xor (g : G) (hgg : g * g = 1) (a b : Bool) :
    bit g (xor a b) = bit g a * bit g b := by
  cases a <;> cases b
  · show (1 : G) = 1 * 1
    rw [mul_one]
  · show g = 1 * g
    rw [one_mul]
  · show g = g * 1
    rw [mul_one]
  · show (1 : G) = g * g
    rw [hgg]

theorem bit_sq (g : G) (hgg : g * g = 1) (c : Bool) : bit g c * bit g c = 1 := by
  cases c
  · show (1 : G) * 1 = 1
    rw [mul_one]
  · exact hgg

theorem algA (b m W c d : G) (hc : ∀ g, c * g = g * c) (hd : ∀ g, d * g = g * d)
    (hbm : b * m = c * (m * b)) (hW : W * m = d * (m * W)) :
    b * W * m = (c * d) * (m * (b * W)) := by
  calc b * W * m = b * (W * m) := mul_assoc _ _ _
    _ = b * (d * (m * W)) := by rw [hW]
    _ = (b * d) * (m * W) := (mul_assoc _ _ _).symm
    _ = (d * b) * (m * W) := by rw [hd b]
    _ = d * ((b * m) * W) := by simp only [mul_assoc]
    _ = d * ((c * (m * b)) * W) := by rw [hbm]
    _ = (d * c) * (m * (b * W)) := by simp only [mul_assoc]
    _ = (c * d) * (m * (b * W)) := by rw [hc d]

theorem algB (u v Wx Wy Wz t w uv : G) (ht : ∀ g, t * g = g * t) (hw : ∀ g, w * g = g * w)
    (hA : Wx * v = t * (v * Wx)) (hB : u * v = uv) (hih : Wx * Wy = w * Wz) :
    u * Wx * (v * Wy) = t * w * (uv * Wz) := by
  calc u * Wx * (v * Wy) = u * (Wx * v) * Wy := by simp only [mul_assoc]
    _ = u * (t * (v * Wx)) * Wy := by rw [hA]
    _ = (u * t) * (v * Wx) * Wy := by simp only [mul_assoc]
    _ = (t * u) * (v * Wx) * Wy := by rw [ht u]
    _ = t * ((u * v) * (Wx * Wy)) := by simp only [mul_assoc]
    _ = t * (uv * (w * Wz)) := by rw [hB, hih]
    _ = t * ((uv * w) * Wz) := by simp only [mul_assoc]
    _ = t * ((w * uv) * Wz) := by rw [hw uv]
    _ = t * w * (uv * Wz) := by simp only [mul_assoc]

theorem algF (A B C H Wx Wy Wz : G) (hA : ∀ g, A * g = g * A) (hB : ∀ g, B * g = g * B)
    (hH : ∀ g, H * g = g * H) (hCC : C * C = 1) (hW : Wx * Wy = H * Wz) :
    (A * Wx) * (B * Wy) = H * (A * (B * C)) * (C * Wz) := by
  calc (A * Wx) * (B * Wy) = A * ((Wx * B) * Wy) := by simp only [mul_assoc]
    _ = A * ((B * Wx) * Wy) := by rw [← hB Wx]
    _ = A * (B * (Wx * Wy)) := by simp only [mul_assoc]
    _ = A * (B * (H * Wz)) := by rw [hW]
    _ = A * ((B * H) * Wz) := by simp only [mul_assoc]
    _ = A * ((H * B) * Wz) := by rw [hH B]
    _ = (A * H) * (B * Wz) := by simp only [mul_assoc]
    _ = (H * A) * (B * Wz) := by rw [hH A]
    _ = H * (A * (B * (1 * Wz))) := by simp only [mul_assoc, one_mul]
    _ = H * (A * (B * ((C * C) * Wz))) := by rw [hCC]
    _ = H * (A * (B * C)) * (C * Wz) := by simp only [mul_assoc]

theorem word_m (z : G) (hz : ∀ g, z * g = g * z) (hzz : z * z = 1) (e : ℕ → G)
    (x : ℕ → Bool) (m : G) :
    ∀ n, (∀ i, i < n → e i * m = z * (m * e i)) →
      word e x n * m = bit z (total x n) * (m * word e x n) := by
  intro n
  induction n with
  | zero =>
    intro _
    show (1 : G) * m = 1 * (m * 1)
    rw [one_mul, one_mul, mul_one]
  | succ n ih =>
    intro h
    have ih' := ih (fun i hi => h i (by omega))
    have hb : bit (e n) (x n) * m = bit z (x n) * (m * bit (e n) (x n)) := by
      cases x n
      · show (1 : G) * m = 1 * (m * 1)
        rw [one_mul, one_mul, mul_one]
      · exact h n (by omega)
    have key := algA (bit (e n) (x n)) m (word e x n) (bit z (x n)) (bit z (total x n))
      (bit_central z hz _) (bit_central z hz _) hb ih'
    rw [← bit_xor z hzz] at key
    exact key

theorem word_bit (z : G) (hz : ∀ g, z * g = g * z) (hzz : z * z = 1) (e : ℕ → G)
    (x : ℕ → Bool) (n : ℕ) (m : G) (h : ∀ i, i < n → e i * m = z * (m * e i)) (b : Bool) :
    word e x n * bit m b = bit z (total x n && b) * (bit m b * word e x n) := by
  cases b
  · show word e x n * 1 = bit z (total x n && false) * (1 * word e x n)
    rw [Bool.and_false, mul_one, one_mul]
    show word e x n = 1 * word e x n
    rw [one_mul]
  · show word e x n * m = bit z (total x n && true) * (m * word e x n)
    rw [Bool.and_true]
    exact word_m z hz hzz e x m n h

theorem word_mul (z : G) (hz : ∀ g, z * g = g * z) (hzz : z * z = 1) (e : ℕ → G)
    (x y : ℕ → Bool) :
    ∀ n, (∀ i, i < n → e i * e i = 1) → (∀ i j, i < j → j < n → e i * e j = z * (e j * e i)) →
      word e x n * word e y n = bit z (whitney x y n) * word e (fun i => xor (x i) (y i)) n := by
  intro n
  induction n with
  | zero =>
    intro _ _
    show (1 : G) * 1 = 1 * 1
    rfl
  | succ n ih =>
    intro h1 h2
    have ih' := ih (fun i hi => h1 i (by omega)) (fun i j hij hj => h2 i j hij (by omega))
    have hA := word_bit z hz hzz e x n (e n) (fun i hi => h2 i n hi (by omega)) (y n)
    have hB : bit (e n) (x n) * bit (e n) (y n) = bit (e n) (xor (x n) (y n)) :=
      (bit_xor (e n) (h1 n (by omega)) (x n) (y n)).symm
    have key := algB (bit (e n) (x n)) (bit (e n) (y n)) (word e x n) (word e y n)
      (word e (fun i => xor (x i) (y i)) n) (bit z (total x n && y n)) (bit z (whitney x y n))
      (bit (e n) (xor (x n) (y n))) (bit_central z hz _) (bit_central z hz _) hA hB ih'
    rw [← bit_xor z hzz] at key
    exact key

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  intro G _ z e n hzz hz he hanti x y a b c
  have hW := Sol.word_mul z hz hzz e x y n he hanti
  have key := Sol.algF (OMA.S_mo_250958.bit z a) (OMA.S_mo_250958.bit z b)
    (OMA.S_mo_250958.bit z c) (OMA.S_mo_250958.bit z (OMA.S_mo_250958.whitney x y n))
    (OMA.S_mo_250958.word e x n) (OMA.S_mo_250958.word e y n)
    (OMA.S_mo_250958.word e (fun i => xor (x i) (y i)) n)
    (Sol.bit_central z hz a) (Sol.bit_central z hz b) (Sol.bit_central z hz _)
    (Sol.bit_sq z hzz c) hW
  rw [← Sol.bit_xor z hzz, ← Sol.bit_xor z hzz, ← Sol.bit_xor z hzz] at key
  exact key
