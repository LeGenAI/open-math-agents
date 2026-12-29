import OMAStatements.S_oeis_a356431_c2

namespace OMA.S_oeis_a356431_c2

/-- The condition defining `next l`. -/
def Elig (l : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.headD 0) ∧ 1 < Nat.gcd k (Nat.divisors (l.headD 0)).card

lemma next_eq (l : List ℕ) : next l = sInf {k | Elig l k} := rfl

/-- `b k` is the head of `terms k`, that is the term `a (k + 2)`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

lemma b_zero : b 0 = 2 := rfl

lemma b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

lemma terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

lemma elig_of_dvd {l : List ℕ} {k d₁ d₂ : ℕ} (hk : 0 < k) (hn : k ∉ l)
    (h₁ : 1 < d₁) (h₁k : d₁ ∣ k) (h₁x : d₁ ∣ l.headD 0)
    (h₂ : 1 < d₂) (h₂k : d₂ ∣ k) (h₂x : d₂ ∣ (Nat.divisors (l.headD 0)).card) : Elig l k := by
  refine ⟨hk, hn, ?_, ?_⟩
  · exact lt_of_lt_of_le h₁ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hk) (Nat.dvd_gcd h₁k h₁x))
  · exact lt_of_lt_of_le h₂ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hk) (Nat.dvd_gcd h₂k h₂x))

lemma two_le_card_divisors {x : ℕ} (hx : 2 ≤ x) : 2 ≤ (Nat.divisors x).card := by
  have h : ({1, x} : Finset ℕ) ⊆ Nat.divisors x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h2 : ({1, x} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  calc 2 = ({1, x} : Finset ℕ).card := h2.symm
    _ ≤ _ := Finset.card_le_card h

lemma elig_exists (l : List ℕ) (hx : 2 ≤ l.headD 0) : ∃ k, Elig l k := by
  set x := l.headD 0 with hxdef
  have ht : 2 ≤ (Nat.divisors x).card := two_le_card_divisors hx
  have hpos : 0 < x * (Nat.divisors x).card := Nat.mul_pos (by omega) (by omega)
  have hge : l.sum + 1 ≤ x * (Nat.divisors x).card * (l.sum + 1) :=
    Nat.le_mul_of_pos_left _ hpos
  refine ⟨x * (Nat.divisors x).card * (l.sum + 1), ?_⟩
  refine elig_of_dvd (Nat.mul_pos hpos (Nat.succ_pos _)) ?_ (by omega : 1 < x)
    ((dvd_mul_right x _).mul_right _) dvd_rfl (by omega : 1 < (Nat.divisors x).card)
    ((dvd_mul_left _ x).mul_right _) dvd_rfl
  intro hm
  have := List.le_sum_of_mem hm
  omega

lemma elig_next (k : ℕ) (hx : 2 ≤ b k) : Elig (terms k) (b (k + 1)) := by
  rw [b_succ, next_eq]
  exact Nat.sInf_mem (elig_exists (terms k) hx)

lemma b_ge_two : ∀ k, 2 ≤ b k
  | 0 => le_of_eq b_zero.symm
  | k + 1 => by
    have he := elig_next k (b_ge_two k)
    have h1 : 1 < Nat.gcd (b (k + 1)) (b k) := he.2.2.1
    have h2 := Nat.gcd_le_left (b k) he.1
    omega

lemma elig_b (k : ℕ) : Elig (terms k) (b (k + 1)) := elig_next k (b_ge_two k)

lemma b_le_of_elig {k m : ℕ} (h : Elig (terms k) m) : b (k + 1) ≤ m := by
  rw [b_succ, next_eq]
  exact Nat.sInf_le h

lemma mem_terms_of_le {j k : ℕ} (h : j ≤ k) : b j ∈ terms k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    rw [b_zero]
    show 2 ∈ [2, 1]
    simp
  | succ k ih =>
    rw [terms_succ, List.mem_cons]
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact Or.inr (ih (by omega))
    · have hj' : j = k + 1 := by omega
      exact Or.inl (by rw [hj'])

lemma mem_terms {k x : ℕ} (h : x ∈ terms k) : x = 1 ∨ ∃ j ≤ k, b j = x := by
  induction k with
  | zero =>
    have h' : x ∈ [2, 1] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl
    · exact Or.inr ⟨0, le_rfl, b_zero⟩
    · exact Or.inl rfl
  | succ k ih =>
    rw [terms_succ, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨k + 1, le_rfl, rfl⟩
    · rcases ih h with h1 | ⟨j, hj, hbj⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, by omega, hbj⟩

lemma b_injective : Function.Injective b := by
  have key : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij hb
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hnot : b (j' + 1) ∉ terms j' := (elig_b j').2.1
    have hm : b i ∈ terms j' := mem_terms_of_le (by omega)
    rw [hb] at hm
    exact hnot hm
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd h.symm (key j i hij)

lemma eventually_gt (m : ℕ) : ∃ N, ∀ k, N ≤ k → m < b k := by
  have hfin : (b ⁻¹' Set.Iic m).Finite :=
    (Set.finite_Iic m).preimage (fun _ _ _ _ h => b_injective h)
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  refine ⟨N0 + 1, fun k hk => ?_⟩
  by_contra hle
  push_neg at hle
  have : k ≤ N0 := hN0 (show k ∈ b ⁻¹' Set.Iic m from hle)
  omega

lemma card_pos_b (k : ℕ) : 0 < (Nat.divisors (b k)).card :=
  Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by have := b_ge_two k; omega)⟩

/-- If `m` is eligible after arbitrarily large terms, then `m` occurs. -/
lemma occurs_of {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ B, ∃ k, B < b k ∧ (∃ d₁, 1 < d₁ ∧ d₁ ∣ m ∧ d₁ ∣ b k) ∧
      ∃ d₂, 1 < d₂ ∧ d₂ ∣ m ∧ d₂ ∣ (Nat.divisors (b k)).card) : ∃ k, b k = m := by
  by_contra hne
  push_neg at hne
  obtain ⟨N, hN⟩ := eventually_gt m
  obtain ⟨k, hBk, ⟨d₁, h₁, h₁m, h₁b⟩, d₂, h₂, h₂m, h₂b⟩ := h (∑ j ∈ Finset.range N, b j)
  have hkN : N ≤ k := by
    by_contra hlt
    push_neg at hlt
    have := Finset.single_le_sum (f := b) (fun j _ => Nat.zero_le (b j)) (Finset.mem_range.2 hlt)
    omega
  have hnot : m ∉ terms k := by
    intro hmem
    rcases mem_terms hmem with h1 | ⟨j, _, hj⟩
    · omega
    · exact hne j hj
  have helig : Elig (terms k) m := elig_of_dvd (by omega) hnot h₁ h₁m h₁b h₂ h₂m h₂b
  have h1 := b_le_of_elig helig
  have h2 := hN (k + 1) (by omega)
  omega

lemma two_dvd_card_divisors {x : ℕ} (hx : x % 4 = 2) : 2 ∣ (Nat.divisors x).card := by
  have hx' : x = 2 * (x / 2) := by omega
  have hodd : Odd (x / 2) := Nat.odd_iff.2 (by omega)
  have hcop : Nat.Coprime 2 (x / 2) := Nat.coprime_two_left.2 hodd
  have h2 : (Nat.divisors 2).card = 2 := by
    rw [Nat.Prime.divisors Nat.prime_two, Finset.card_pair (by norm_num)]
  rw [hx', Nat.Coprime.card_divisors_mul hcop, h2]
  exact dvd_mul_right 2 _

lemma not_four_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ 4 ∣ (if p = q then p else p * q) := by
  split_ifs with hpq
  · intro h
    rcases hp.eq_one_or_self_of_dvd 4 h with h4 | h4
    · omega
    · rw [← h4] at hp
      exact (by norm_num : ¬ Nat.Prime 4) hp
  · intro h
    have h2 : 2 ∣ p * q := Nat.dvd_trans (by norm_num : 2 ∣ 4) h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h2p | h2q
    · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2p).symm
      rw [hp2] at h hpq
      have h2q : 2 ∣ q := by omega
      have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2q).symm
      exact hpq hq2.symm
    · have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2q).symm
      rw [hq2] at h hpq
      have h2p : 2 ∣ p := by omega
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2p).symm
      exact hpq hp2

lemma cand {d B : ℕ} (hd : ¬ 4 ∣ d) (hd0 : 0 < d) :
    ∃ e, d ∣ e ∧ e % 4 = 2 ∧ B < e ∧ e ≤ 2 * d * (2 * B + 1) := by
  by_cases h2 : 2 ∣ d
  · obtain ⟨d', rfl⟩ := h2
    have hd' : d' % 2 = 1 := by omega
    refine ⟨2 * d' * (2 * B + 1), dvd_mul_right _ _, ?_, ?_, ?_⟩
    · have hw : (d' * (2 * B + 1)) % 2 = 1 := by rw [Nat.mul_mod, hd']; omega
      have he : 2 * d' * (2 * B + 1) = 2 * (d' * (2 * B + 1)) := by ring
      omega
    · have h1 : 1 ≤ d' := by omega
      have : 2 * B + 1 ≤ d' * (2 * B + 1) := Nat.le_mul_of_pos_left _ h1
      have he : 2 * d' * (2 * B + 1) = 2 * (d' * (2 * B + 1)) := by ring
      omega
    · exact Nat.mul_le_mul_right _ (by omega)
  · have hd' : d % 2 = 1 := by omega
    refine ⟨2 * d * (2 * B + 1), Dvd.intro (2 * (2 * B + 1)) (by ring), ?_, ?_, le_rfl⟩
    · have hw : (d * (2 * B + 1)) % 2 = 1 := by rw [Nat.mul_mod, hd']; omega
      have he : 2 * d * (2 * B + 1) = 2 * (d * (2 * B + 1)) := by ring
      omega
    · have : 2 * B + 1 ≤ d * (2 * B + 1) := Nat.le_mul_of_pos_left _ hd0
      have he : 2 * d * (2 * B + 1) = 2 * (d * (2 * B + 1)) := by ring
      omega

lemma card_div_mul_le (m n : ℕ) :
    (Nat.divisors (m * n)).card ≤ (Nat.divisors m).card * (Nat.divisors n).card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

lemma card_div_d_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (Nat.divisors (if p = q then p else p * q)).card ≤ 4 := by
  have h2 : ∀ r : ℕ, r.Prime → (Nat.divisors r).card = 2 := fun r hr => by
    rw [Nat.Prime.divisors hr, Finset.card_pair hr.one_lt.ne]
  split_ifs
  · rw [h2 p hp]; norm_num
  · calc _ ≤ (Nat.divisors p).card * (Nat.divisors q).card := card_div_mul_le p q
      _ = 4 := by rw [h2 p hp, h2 q hq]

/-- If all terms `≡ 2 (mod 4)` are at most `B`, each step has a controlled shape. -/
lemma step_struct {B : ℕ} (H : ∀ j, b j % 4 = 2 → b j ≤ B) (k : ℕ) :
    ∃ p q k', p.Prime ∧ q.Prime ∧ p ∣ b k ∧ q ∣ (Nat.divisors (b k)).card ∧
      b (k + 1) = (if p = q then p else p * q) * k' ∧ k' ≤ 2 * (2 * B + 1) := by
  obtain ⟨hpos, _, hg1, hg2⟩ := elig_b k
  change 1 < Nat.gcd (b (k + 1)) (b k) at hg1
  change 1 < Nat.gcd (b (k + 1)) (Nat.divisors (b k)).card at hg2
  have hp : (Nat.gcd (b (k + 1)) (b k)).minFac.Prime := Nat.minFac_prime (by omega)
  have hq : (Nat.gcd (b (k + 1)) (Nat.divisors (b k)).card).minFac.Prime :=
    Nat.minFac_prime (by omega)
  have hpy : (Nat.gcd (b (k + 1)) (b k)).minFac ∣ b (k + 1) :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpx : (Nat.gcd (b (k + 1)) (b k)).minFac ∣ b k :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hqy : (Nat.gcd (b (k + 1)) (Nat.divisors (b k)).card).minFac ∣ b (k + 1) :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hqt : (Nat.gcd (b (k + 1)) (Nat.divisors (b k)).card).minFac ∣ (Nat.divisors (b k)).card :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  generalize (Nat.gcd (b (k + 1)) (b k)).minFac = p at hp hpy hpx
  generalize (Nat.gcd (b (k + 1)) (Nat.divisors (b k)).card).minFac = q at hq hqy hqt
  have hdy : (if p = q then p else p * q) ∣ b (k + 1) := by
    split_ifs with hpq
    · exact hpy
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpy hqy
  have hpd : p ∣ (if p = q then p else p * q) := by
    split_ifs
    · exact dvd_rfl
    · exact dvd_mul_right p q
  have hqd : q ∣ (if p = q then p else p * q) := by
    split_ifs with hpq
    · rw [hpq]
    · exact dvd_mul_left q p
  have hd0 : 0 < (if p = q then p else p * q) := Nat.pos_of_dvd_of_pos hdy hpos
  obtain ⟨e, hde, he4, hBe, heb⟩ := cand (B := B) (not_four_dvd hp hq) hd0
  have he_elig : Elig (terms k) e := by
    refine elig_of_dvd (d₁ := p) (d₂ := q) (by omega) ?_ hp.one_lt (hpd.trans hde) hpx
      hq.one_lt (hqd.trans hde) hqt
    intro hm
    rcases mem_terms hm with h1 | ⟨j, _, hj⟩
    · omega
    · have := H j (by rw [hj]; exact he4)
      omega
  have hye : b (k + 1) ≤ e := b_le_of_elig he_elig
  obtain ⟨k', hk'⟩ := hdy
  refine ⟨p, q, k', hp, hq, hpx, hqt, hk', ?_⟩
  have h1 : (if p = q then p else p * q) * k' ≤ (if p = q then p else p * q) * (2 * (2 * B + 1)) := by
    calc (if p = q then p else p * q) * k' = b (k + 1) := hk'.symm
      _ ≤ e := hye
      _ ≤ 2 * (if p = q then p else p * q) * (2 * B + 1) := heb
      _ = (if p = q then p else p * q) * (2 * (2 * B + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hd0

lemma bounded_of {B : ℕ} (H : ∀ j, b j % 4 = 2 → b j ≤ B) :
    ∀ k, (∀ r, r.Prime → r ∣ b k → r ≤ 8 * (2 * B + 1)) ∧
      (Nat.divisors (b k)).card ≤ 8 * (2 * B + 1) := by
  intro k
  induction k with
  | zero =>
    rw [b_zero]
    refine ⟨fun r _ hr2 => ?_, ?_⟩
    · have := Nat.le_of_dvd (by norm_num) hr2
      omega
    · rw [Nat.Prime.divisors Nat.prime_two, Finset.card_pair (by norm_num)]
      omega
  | succ k ih =>
    obtain ⟨ihp, iht⟩ := ih
    obtain ⟨p, q, k', hp, hq, hpx, hqt, hyk, hk'⟩ := step_struct H k
    have hqle : q ≤ 8 * (2 * B + 1) := (Nat.le_of_dvd (card_pos_b k) hqt).trans iht
    have hple : p ≤ 8 * (2 * B + 1) := ihp p hp hpx
    have hk'0 : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · have := b_ge_two (k + 1)
        rw [hyk, h0, Nat.mul_zero] at this
        omega
      · exact h0
    rw [hyk]
    refine ⟨fun r hr hrd => ?_, ?_⟩
    · rcases (Nat.Prime.dvd_mul hr).1 hrd with hrd | hrd
      · split_ifs at hrd with hpq
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrd]; exact hple
        · rcases (Nat.Prime.dvd_mul hr).1 hrd with hrd | hrd
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrd]; exact hple
          · rw [(Nat.prime_dvd_prime_iff_eq hr hq).1 hrd]; exact hqle
      · have := Nat.le_of_dvd hk'0 hrd
        omega
    · calc (Nat.divisors ((if p = q then p else p * q) * k')).card
          ≤ (Nat.divisors (if p = q then p else p * q)).card * (Nat.divisors k').card :=
            card_div_mul_le _ _
        _ ≤ 4 * k' := Nat.mul_le_mul (card_div_d_le hp hq) (Nat.card_divisors_le_self k')
        _ ≤ 8 * (2 * B + 1) := by omega

/-- Arbitrarily large terms are `≡ 2 (mod 4)`. -/
lemma twice_odd_unbounded (B : ℕ) : ∃ k, b k % 4 = 2 ∧ B < b k := by
  by_contra hcon
  push_neg at hcon
  have hb := bounded_of hcon
  have hall : ∀ k, b k ≤ 8 * (2 * B + 1) * (8 * (2 * B + 1)) * (2 * (2 * B + 1)) + 2 := by
    intro k
    rcases k with _ | k
    · rw [b_zero]; omega
    · obtain ⟨p, q, k', hp, hq, hpx, hqt, hyk, hk'⟩ := step_struct hcon k
      have hple : p ≤ 8 * (2 * B + 1) := (hb k).1 p hp hpx
      have hqle : q ≤ 8 * (2 * B + 1) := (Nat.le_of_dvd (card_pos_b k) hqt).trans (hb k).2
      have hd : (if p = q then p else p * q) ≤ 8 * (2 * B + 1) * (8 * (2 * B + 1)) := by
        split_ifs
        · exact hple.trans (Nat.le_mul_self _)
        · exact Nat.mul_le_mul hple hqle
      rw [hyk]
      calc (if p = q then p else p * q) * k'
          ≤ 8 * (2 * B + 1) * (8 * (2 * B + 1)) * (2 * (2 * B + 1)) := Nat.mul_le_mul hd hk'
        _ ≤ _ := Nat.le_add_right _ _
  obtain ⟨N, hN⟩ := eventually_gt (8 * (2 * B + 1) * (8 * (2 * B + 1)) * (2 * (2 * B + 1)) + 2)
  have h1 := hN N le_rfl
  have h2 := hall N
  omega

lemma even_occurs {m : ℕ} (hm : 2 ≤ m) (he : 2 ∣ m) : ∃ k, b k = m := by
  refine occurs_of hm (fun B => ?_)
  obtain ⟨k, hk4, hBk⟩ := twice_odd_unbounded B
  exact ⟨k, hBk, ⟨2, by norm_num, he, by omega⟩, 2, by norm_num, he, two_dvd_card_divisors hk4⟩

lemma odd_occurs {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) : ∃ k, b k = m := by
  refine occurs_of (m := m) (by omega) (fun B => ?_)
  have hodd : Odd (m * (2 * B + 1)) := Nat.odd_iff.2 (by rw [Nat.mul_mod, ho]; omega)
  have hpow : 0 < 2 ^ (m - 1) := by positivity
  have h1 : 2 * B + 1 ≤ m * (2 * B + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : m * (2 * B + 1) ≤ 2 ^ (m - 1) * (m * (2 * B + 1)) := Nat.le_mul_of_pos_left _ hpow
  have hv2 : 2 ∣ 2 ^ (m - 1) * (m * (2 * B + 1)) :=
    Dvd.dvd.mul_right (dvd_pow_self 2 (by omega : m - 1 ≠ 0)) _
  obtain ⟨k, hk⟩ := even_occurs (by omega) hv2
  refine ⟨k, by rw [hk]; omega, ⟨m, by omega, dvd_rfl, ?_⟩, m, by omega, dvd_rfl, ?_⟩
  · rw [hk]
    exact Dvd.dvd.mul_left (dvd_mul_right m _) _
  · rw [hk, Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)),
      Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range,
      Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact dvd_mul_right m _

lemma getD_map_range (n i : ℕ) (h : i < n) : ((List.range n).map b).getD i 0 = b i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range h]

lemma terms_reverse (k : ℕ) : (terms k).reverse = 1 :: (List.range (k + 1)).map b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, List.reverse_cons, ih, List.range_succ (n := k + 1), List.map_append]
    rfl

lemma a_one : a 1 = 1 := by
  unfold a
  rw [if_neg (by norm_num), terms_reverse]
  rfl

lemma a_add_two (k : ℕ) : a (k + 2) = b k := by
  unfold a
  rw [if_neg (by omega), terms_reverse, show k + 2 - 1 = k + 1 by omega, List.getD_cons_succ]
  exact getD_map_range _ _ (by omega)

theorem main_proof : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have ha : ∀ n, 1 ≤ n → (n = 1 ∧ a n = 1) ∨ (∃ k, n = k + 2 ∧ a n = b k) := by
    intro n hn
    rcases n with _ | _ | k
    · omega
    · exact Or.inl ⟨rfl, a_one⟩
    · exact Or.inr ⟨k, rfl, a_add_two k⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    show 1 ≤ a n
    rcases ha n hn with ⟨_, h⟩ | ⟨k, _, h⟩
    · rw [h]
    · rw [h]; have := b_ge_two k; omega
  · intro n hn n' hn' h
    rcases ha n hn with ⟨rfl, h1⟩ | ⟨k, rfl, h1⟩ <;>
      rcases ha n' hn' with ⟨rfl, h2⟩ | ⟨k', rfl, h2⟩
    · rfl
    · exfalso; have := b_ge_two k'; rw [h1, h2] at h; omega
    · exfalso; have := b_ge_two k; rw [h1, h2] at h; omega
    · rw [h1, h2] at h; rw [b_injective h]
  · intro m hm
    have hm' : 1 ≤ m := hm
    show m ∈ a '' {n | 1 ≤ n}
    rcases Nat.lt_or_ge m 2 with h | h
    · exact ⟨1, show 1 ≤ 1 from le_rfl, by rw [a_one]; omega⟩
    · obtain ⟨k, hk⟩ : ∃ k, b k = m := by
        rcases Nat.even_or_odd m with he | ho
        · exact even_occurs h (even_iff_two_dvd.1 he)
        · exact odd_occurs (by have := Nat.odd_iff.1 ho; omega) (Nat.odd_iff.1 ho)
      exact ⟨k + 2, show 1 ≤ k + 2 by omega, by rw [a_add_two, hk]⟩

end OMA.S_oeis_a356431_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a356431_c2.main :=
  OMA.S_oeis_a356431_c2.main_proof
