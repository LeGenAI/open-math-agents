import OMAStatements.S_mo_462348
import Mathlib.Tactic.NoncommRing

namespace Sol

open OMA.S_mo_462348

/-! ## Part 1: the Weyl word -/

theorem applyWord_append {n : ℕ} (l1 l2 : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (l1 ++ l2) v = applyWord l1 (applyWord l2 v) := by
  induction l1 with
  | nil => rfl
  | cons k l ih =>
    show simpleRefl k (applyWord (l ++ l2) v) = simpleRefl k (applyWord l (applyWord l2 v))
    rw [ih]

theorem asc_len (n : ℕ) : ∀ (m : ℕ) (h : m ≤ n + 1), (ascPrefix n m h).length = m
  | 0, _ => rfl
  | m + 1, h => by
    show (ascPrefix n m (by omega) ++ [(⟨m, h⟩ : Fin (n + 1))]).length = m + 1
    rw [List.length_append, asc_len n m (by omega), List.length_singleton]

theorem weyl_len (n : ℕ) : (weylWord n).length = 2 * n + 1 := by
  unfold weylWord
  rw [List.length_append, List.length_append, List.length_reverse, asc_len,
    List.length_singleton]
  omega

theorem sR_lt {n : ℕ} (k : Fin (n + 1)) (kv : ℕ) (hkv : k.val = kv) (hk : kv < n)
    (k1 : Fin (n + 1)) (hk1 : k1.val = kv + 1) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl k v a = if a.val = kv then v k1 else if a.val = kv + 1 then v k else v a := by
  have hk' : k.val < n := by omega
  have e1 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = k1 :=
    Fin.ext (by show k.val + 1 = k1.val; omega)
  unfold simpleRefl
  rw [dif_pos hk']
  show (if a = k then v ⟨k.val + 1, by omega⟩ else
    if a = ⟨k.val + 1, by omega⟩ then v k else v a) = _
  rw [e1]
  by_cases h1 : a = k
  · rw [if_pos h1, if_pos (show a.val = kv by rw [h1]; exact hkv)]
  · rw [if_neg h1, if_neg (show ¬ a.val = kv by intro h; apply h1; apply Fin.ext; omega)]
    by_cases h2 : a = k1
    · rw [if_pos h2, if_pos (show a.val = kv + 1 by rw [h2]; exact hk1)]
    · rw [if_neg h2, if_neg (show ¬ a.val = kv + 1 by intro h; apply h2; apply Fin.ext; omega)]

theorem sR_last {n : ℕ} (k : Fin (n + 1)) (hk : ¬ k.val < n) (v : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) :
    simpleRefl k v a = if a.val = k.val then -v k else v a := by
  unfold simpleRefl
  rw [dif_neg hk]
  show (if a = k then -v k else v a) = _
  by_cases h1 : a = k
  · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
  · rw [if_neg h1, if_neg (show ¬ a.val = k.val from fun h => h1 (Fin.ext h))]

theorem rev_apply (n : ℕ) : ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a b : Fin (n + 1)),
    b.val = (if a.val < m then a.val + 1 else if a.val = m then 0 else a.val) →
    applyWord (ascPrefix n m (by omega)).reverse v a = v b := by
  intro m
  induction m with
  | zero =>
    intro hm v a b hb
    have : a = b := Fin.ext (by split_ifs at hb <;> omega)
    subst this
    rfl
  | succ m ih =>
    intro hm v a b hb
    have e : (ascPrefix n (m + 1) (by omega)).reverse =
        (⟨m, by omega⟩ : Fin (n + 1)) :: (ascPrefix n m (by omega)).reverse := by
      show (ascPrefix n m (by omega) ++ [(⟨m, by omega⟩ : Fin (n + 1))]).reverse = _
      rw [List.reverse_append]
      rfl
    rw [e]
    show simpleRefl ⟨m, by omega⟩ (applyWord (ascPrefix n m (by omega)).reverse v) a = v b
    rw [sR_lt ⟨m, by omega⟩ m rfl (by omega) ⟨m + 1, by omega⟩ rfl]
    split_ifs with h1 h2
    · exact ih (by omega) v _ b (by
        show b.val = (if m + 1 < m then m + 1 + 1 else if m + 1 = m then 0 else m + 1)
        split_ifs at hb ⊢ <;> omega)
    · exact ih (by omega) v _ b (by
        show b.val = (if m < m then m + 1 else if m = m then 0 else m)
        split_ifs at hb ⊢ <;> omega)
    · exact ih (by omega) v a b (by split_ifs at hb ⊢ <;> omega)

theorem fwd_apply (n : ℕ) : ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a b : Fin (n + 1)),
    b.val = (if a.val = 0 then m else if a.val ≤ m then a.val - 1 else a.val) →
    applyWord (ascPrefix n m (by omega)) v a = v b := by
  intro m
  induction m with
  | zero =>
    intro hm v a b hb
    have : a = b := Fin.ext (by split_ifs at hb <;> omega)
    subst this
    rfl
  | succ m ih =>
    intro hm v a b hb
    show applyWord (ascPrefix n m (by omega) ++ [(⟨m, by omega⟩ : Fin (n + 1))]) v a = v b
    rw [applyWord_append]
    show applyWord (ascPrefix n m (by omega)) (simpleRefl ⟨m, by omega⟩ v) a = v b
    obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1),
        c.val = (if a.val = 0 then m else if a.val ≤ m then a.val - 1 else a.val) :=
      ⟨⟨if a.val = 0 then m else if a.val ≤ m then a.val - 1 else a.val,
        by split_ifs <;> omega⟩, rfl⟩
    rw [ih (by omega) _ a c hc, sR_lt ⟨m, by omega⟩ m rfl (by omega) ⟨m + 1, by omega⟩ rfl]
    split_ifs with h1 h2
    · exact congrArg v (Fin.ext (by show m + 1 = b.val; split_ifs at hc hb <;> omega))
    · exact congrArg v (Fin.ext (by show m = b.val; split_ifs at hc hb <;> omega))
    · exact congrArg v (Fin.ext (by split_ifs at hc hb <;> omega))

theorem weyl_apply (n : ℕ) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (weylWord n) v a = if a.val = 0 then -v a else v a := by
  unfold weylWord
  rw [applyWord_append, applyWord_append]
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1),
      b.val = (if a.val = 0 then n else if a.val ≤ n then a.val - 1 else a.val) :=
    ⟨⟨if a.val = 0 then n else if a.val ≤ n then a.val - 1 else a.val,
      by split_ifs <;> omega⟩, rfl⟩
  rw [fwd_apply n n le_rfl _ a b hb]
  show simpleRefl (Fin.last n) (applyWord (ascPrefix n n (by omega)).reverse v) b = _
  rw [sR_last (Fin.last n) (show ¬ n < n by omega) _ b]
  by_cases ha : a.val = 0
  · have hbn : b.val = n := by rw [hb, if_pos ha]
    rw [if_pos (show b.val = (Fin.last n).val from hbn), if_pos ha]
    rw [rev_apply n n le_rfl v (Fin.last n) a (by
      show a.val = (if n < n then n + 1 else if n = n then 0 else n)
      rw [if_neg (lt_irrefl n), if_pos rfl]
      exact ha)]
  · have hb1 : b.val = a.val - 1 := by rw [hb, if_neg ha, if_pos (show a.val ≤ n by omega)]
    rw [if_neg (show ¬ b.val = (Fin.last n).val by show ¬ b.val = n; omega), if_neg ha]
    exact rev_apply n n le_rfl v b a (by rw [if_pos (show b.val < n by omega)]; omega)

/-! ## Root vectors -/

theorem rB {n : ℕ} (a c : Fin (n + 1)) (av cv : ℕ) (hav : a.val = av) (hcv : c.val = cv) :
    rootBasis a c = if cv = av then 1 else 0 := by
  subst hav
  subst hcv
  show (if c = a then (1:ℤ) else 0) = _
  by_cases h : c = a
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (show ¬ c.val = a.val from fun h' => h (Fin.ext h'))]

set_option maxHeartbeats 1000000 in
theorem cR (n : ℕ) (r : Fin (2 * n + 1)) (rv : ℕ) (hrv : r.val = rv) (a : Fin (n + 1))
    (av : ℕ) (hav : a.val = av) :
    convexRoot n r a = if av = 0 then 1 else if rv < n ∧ av = rv + 1 then -1
      else if n < rv ∧ av + rv = 2 * n + 1 then 1 else 0 := by
  subst hrv
  subst hav
  unfold convexRoot
  by_cases h1 : r.val < n
  · rw [dif_pos h1]
    show rootBasis 0 a - rootBasis ⟨r.val + 1, by omega⟩ a = _
    rw [rB 0 a 0 a.val rfl rfl, rB ⟨r.val + 1, by omega⟩ a (r.val + 1) a.val rfl rfl]
    split_ifs <;> omega
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2]
      show rootBasis 0 a = _
      rw [rB 0 a 0 a.val rfl rfl]
      split_ifs <;> omega
    · rw [dif_neg h2]
      show rootBasis 0 a + rootBasis ⟨2 * n + 1 - r.val, by omega⟩ a = _
      rw [rB 0 a 0 a.val rfl rfl, rB ⟨2 * n + 1 - r.val, by omega⟩ a (2 * n + 1 - r.val) a.val
        rfl rfl]
      split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem cS (n : ℕ) (r : Fin (2 * n + 1)) (a : Fin (n + 1)) :
    (a.val = 0 ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ r.val < n ∧ a.val = r.val + 1 ∧ convexRoot n r a = -1) ∨
    (a.val ≠ 0 ∧ n < r.val ∧ a.val + r.val = 2 * n + 1 ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ (n ≤ r.val ∨ a.val ≠ r.val + 1) ∧ (r.val ≤ n ∨ a.val + r.val ≠ 2 * n + 1) ∧
      convexRoot n r a = 0) := by
  rw [cR n r r.val rfl a a.val rfl]
  split_ifs <;> omega

theorem pos_conv (n : ℕ) (r : Fin (2 * n + 1)) : isPosRootB (convexRoot n r) := by
  unfold convexRoot
  by_cases h1 : r.val < n
  · rw [dif_pos h1]
    exact Or.inr ⟨0, ⟨r.val + 1, by omega⟩, by show (0:ℕ) < r.val + 1; omega, Or.inl rfl⟩
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2]
      exact Or.inl ⟨0, rfl⟩
    · rw [dif_neg h2]
      exact Or.inr ⟨0, ⟨2 * n + 1 - r.val, by omega⟩,
        by show (0:ℕ) < 2 * n + 1 - r.val; omega, Or.inr rfl⟩

theorem leadC {n : ℕ} (v : Fin (n + 1) → ℤ) (hv : isPosRootB v) :
    ∃ c : Fin (n + 1), v c = 1 ∧ ∀ d : Fin (n + 1), d.val < c.val → v d = 0 := by
  rcases hv with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
  · refine ⟨a, ?_, fun d hd => ?_⟩
    · rw [rB a a a.val a.val rfl rfl]
      split_ifs <;> omega
    · rw [rB a d a.val d.val rfl rfl]
      split_ifs <;> omega
  · have hab' : a.val < b.val := hab
    refine ⟨a, ?_, fun d hd => ?_⟩
    · show rootBasis a a - rootBasis b a = 1
      rw [rB a a a.val a.val rfl rfl, rB b a b.val a.val rfl rfl]
      split_ifs <;> omega
    · show rootBasis a d - rootBasis b d = 0
      rw [rB a d a.val d.val rfl rfl, rB b d b.val d.val rfl rfl]
      split_ifs <;> omega
  · have hab' : a.val < b.val := hab
    refine ⟨a, ?_, fun d hd => ?_⟩
    · show rootBasis a a + rootBasis b a = 1
      rw [rB a a a.val a.val rfl rfl, rB b a b.val a.val rfl rfl]
      split_ifs <;> omega
    · show rootBasis a d + rootBasis b d = 0
      rw [rB a d a.val d.val rfl rfl, rB b d b.val d.val rfl rfl]
      split_ifs <;> omega

theorem notBoth {n : ℕ} (v : Fin (n + 1) → ℤ) (h1 : isPosRootB v)
    (h2 : isPosRootB (negRoot v)) : False := by
  obtain ⟨c, hc1, hc2⟩ := leadC v h1
  obtain ⟨d, hd1, hd2⟩ := leadC _ h2
  have hd1' : -v d = 1 := hd1
  rcases lt_trichotomy c.val d.val with h | h | h
  · have h3 : negRoot v c = 0 := hd2 c h
    have h4 : -v c = 0 := h3
    omega
  · have : c = d := Fin.ext h
    subst this
    omega
  · have h3 := hc2 d h
    omega

set_option maxHeartbeats 1000000 in
theorem invSet (n : ℕ) (γ : Fin (n + 1) → ℤ) (h1 : isPosRootB γ)
    (h2 : isPosRootB (negRoot (applyWord (weylWord n) γ))) :
    ∃ r : Fin (2 * n + 1), γ = convexRoot n r := by
  by_cases h0 : γ 0 = 0
  · exfalso
    have e : applyWord (weylWord n) γ = γ := by
      funext a
      rw [weyl_apply]
      split_ifs with ha
      · have : a = 0 := Fin.ext ha
        subst this
        omega
      · rfl
    rw [e] at h2
    exact notBoth γ h1 h2
  · rcases h1 with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
    · have ha : a.val = 0 := by
        have h0' := h0
        rw [rB a 0 a.val 0 rfl rfl] at h0'
        split_ifs at h0' <;> omega
      refine ⟨⟨n, by omega⟩, ?_⟩
      funext c
      rw [rB a c a.val c.val rfl rfl, cR n ⟨n, by omega⟩ n rfl c c.val rfl]
      split_ifs <;> omega
    · have hab' : a.val < b.val := hab
      have ha : a.val = 0 := by
        have h0' : ¬ (rootBasis a 0 - rootBasis b 0 = 0) := h0
        rw [rB a 0 a.val 0 rfl rfl, rB b 0 b.val 0 rfl rfl] at h0'
        split_ifs at h0' <;> omega
      refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      funext c
      show rootBasis a c - rootBasis b c = _
      rw [rB a c a.val c.val rfl rfl, rB b c b.val c.val rfl rfl,
        cR n ⟨b.val - 1, by omega⟩ (b.val - 1) rfl c c.val rfl]
      split_ifs <;> omega
    · have hab' : a.val < b.val := hab
      have ha : a.val = 0 := by
        have h0' : ¬ (rootBasis a 0 + rootBasis b 0 = 0) := h0
        rw [rB a 0 a.val 0 rfl rfl, rB b 0 b.val 0 rfl rfl] at h0'
        split_ifs at h0' <;> omega
      refine ⟨⟨2 * n + 1 - b.val, by omega⟩, ?_⟩
      funext c
      show rootBasis a c + rootBasis b c = _
      rw [rB a c a.val c.val rfl rfl, rB b c b.val c.val rfl rfl,
        cR n ⟨2 * n + 1 - b.val, by omega⟩ (2 * n + 1 - b.val) rfl c c.val rfl]
      split_ifs <;> omega

theorem part1 (n : ℕ) :
    (weylWord n).length = 2 * n + 1 ∧
      (∀ v : Fin (n + 1) → ℤ,
        applyWord (weylWord n) v 0 = -v 0 ∧
        ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a) ∧
      (∀ r : Fin (2 * n + 1),
        isPosRootB (convexRoot n r) ∧
        applyWord (weylWord n) (convexRoot n r) =
          negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩)) ∧
      (∀ γ : Fin (n + 1) → ℤ,
        isPosRootB γ → isPosRootB (negRoot (applyWord (weylWord n) γ)) →
        ∃ r : Fin (2 * n + 1), γ = convexRoot n r) := by
  refine ⟨weyl_len n, fun v => ⟨?_, fun a ha => ?_⟩, fun r => ⟨pos_conv n r, ?_⟩,
    fun γ h1 h2 => invSet n γ h1 h2⟩
  · rw [weyl_apply]
    exact if_pos rfl
  · rw [weyl_apply]
    exact if_neg (fun h => ha (Fin.ext h))
  · funext a
    rw [weyl_apply]
    show _ = -(convexRoot n ⟨2 * n - r.val, by omega⟩ a)
    rw [cR n r r.val rfl a a.val rfl, cR n ⟨2 * n - r.val, by omega⟩ (2 * n - r.val) rfl a a.val rfl]
    split_ifs <;> omega

/-! ## Part 2: inner products -/

theorem sumInd (n j : ℕ) (hj : j < n + 1) :
    ∑ a : Fin (n + 1), (if a.val = j then (1:ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · show (if j = j then (1:ℤ) else 0) = 1
    rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (show ¬ b.val = j from fun h => hb (Fin.ext h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1000000 in
theorem inner_eq (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r.val < s.val) :
    rootInner (convexRoot n r) (convexRoot n s) = if r.val + s.val = 2 * n then 0 else 1 := by
  unfold rootInner
  split_ifs with h
  · have e : ∀ a : Fin (n + 1), convexRoot n r a * convexRoot n s a =
        (if a.val = 0 then (1:ℤ) else 0) - (if a.val = r.val + 1 then (1:ℤ) else 0) := by
      intro a
      rw [cR n r r.val rfl a a.val rfl, cR n s s.val rfl a a.val rfl]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_sub_distrib, sumInd n 0 (by omega),
      sumInd n (r.val + 1) (by omega), sub_self]
  · have e : ∀ a : Fin (n + 1), convexRoot n r a * convexRoot n s a =
        (if a.val = 0 then (1:ℤ) else 0) := by
      intro a
      rw [cR n r r.val rfl a a.val rfl, cR n s s.val rfl a a.val rfl]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun a _ => e a), sumInd n 0 (by omega)]

set_option maxHeartbeats 1000000 in
theorem part2c_mp (n : ℕ) (r s u v : Fin (2 * n + 1)) (hru : r.val < u.val) (huv : u.val ≤ v.val)
    (hvs : v.val < s.val)
    (hv : ∀ p : Fin (n + 1),
      convexRoot n u p + convexRoot n v p = convexRoot n r p + convexRoot n s p) :
    r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n := by
  by_cases hr : r.val < n
  · have hrs : r.val + s.val = 2 * n := by
      obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = r.val + 1 := ⟨⟨r.val + 1, by omega⟩, rfl⟩
      have e := hv p
      have c1 := cS n r p
      have c2 := cS n s p
      have c3 := cS n u p
      have c4 := cS n v p
      omega
    refine ⟨hrs, ?_⟩
    rcases lt_trichotomy u.val n with hu | hu | hu
    · obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = u.val + 1 := ⟨⟨u.val + 1, by omega⟩, rfl⟩
      have e := hv p
      have c1 := cS n r p
      have c2 := cS n s p
      have c3 := cS n u p
      have c4 := cS n v p
      omega
    · by_cases hvn : v.val = n
      · omega
      · obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = 2 * n + 1 - v.val :=
          ⟨⟨2 * n + 1 - v.val, by omega⟩, rfl⟩
        have e := hv p
        have c1 := cS n r p
        have c2 := cS n s p
        have c3 := cS n u p
        have c4 := cS n v p
        omega
    · obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = 2 * n + 1 - u.val :=
        ⟨⟨2 * n + 1 - u.val, by omega⟩, rfl⟩
      have e := hv p
      have c1 := cS n r p
      have c2 := cS n s p
      have c3 := cS n u p
      have c4 := cS n v p
      omega
  · exfalso
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = 2 * n + 1 - u.val :=
      ⟨⟨2 * n + 1 - u.val, by omega⟩, rfl⟩
    have e := hv p
    have c1 := cS n r p
    have c2 := cS n s p
    have c3 := cS n u p
    have c4 := cS n v p
    omega

set_option maxHeartbeats 1000000 in
theorem part2 (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r < s) :
    (r.val + s.val = 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
        (fun a => convexRoot n r a + convexRoot n s a) =
          (fun a => 2 * rootBasis (0 : Fin (n + 1)) a)) ∧
      (r.val + s.val ≠ 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 1) ∧
      (∀ u v : Fin (2 * n + 1), r < u → u ≤ v → v < s →
        ((fun a => convexRoot n u a + convexRoot n v a) =
         (fun a => convexRoot n r a + convexRoot n s a) ↔
         r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n)) := by
  have hrs' : r.val < s.val := hrs
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun u v hru huv hvs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [inner_eq n r s hrs', if_pos h]
  · funext a
    show convexRoot n r a + convexRoot n s a = 2 * rootBasis (0 : Fin (n + 1)) a
    rw [rB (0 : Fin (n + 1)) a 0 a.val rfl rfl]
    have c1 := cS n r a
    have c2 := cS n s a
    split_ifs <;> omega
  · rw [inner_eq n r s hrs', if_neg h]
  · exact part2c_mp n r s u v hru huv hvs (fun p => congrFun h p)
  · obtain ⟨h1, h2⟩ := h
    have hu : r.val < u.val := hru
    have hv : u.val ≤ v.val := huv
    have hvs' : v.val < s.val := hvs
    funext a
    show convexRoot n u a + convexRoot n v a = convexRoot n r a + convexRoot n s a
    have c1 := cS n r a
    have c2 := cS n s a
    have c3 := cS n u a
    have c4 := cS n v a
    omega

/-! ## Part 3: the presentation isomorphism -/

theorem e_y {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1))
    (hr : r.val < n) (j : Fin n) (hj : j.val = n - 1 - r.val) :
    eucToSchubert z0 x y r = y j := by
  unfold eucToSchubert
  rw [dif_pos hr]
  exact congrArg y (Fin.ext (by show n - 1 - r.val = j.val; omega))

theorem e_z {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1))
    (hr : r.val = n) : eucToSchubert z0 x y r = z0 := by
  unfold eucToSchubert
  rw [dif_neg (show ¬ r.val < n by omega), dif_pos hr]

theorem e_x {A : Type*} {n : ℕ} (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1))
    (hr : n < r.val) (j : Fin n) (hj : j.val = r.val - (n + 1)) :
    eucToSchubert z0 x y r = x j := by
  unfold eucToSchubert
  rw [dif_neg (show ¬ r.val < n by omega), dif_neg (show ¬ r.val = n by omega)]
  exact congrArg x (Fin.ext (by show r.val - (n + 1) = j.val; omega))

theorem qinvq {A : Type*} [Ring A] (q qInv : A) (hq : isCentralScalar q)
    (hqq : q * qInv = 1) : qInv * q = 1 := by
  rw [← hq qInv]
  exact hqq

theorem clC {A : Type*} [Ring A] (s a b : A) (hs : isCentralScalar s) :
    a * (s * b) = s * (a * b) := by
  rw [← mul_assoc, ← hs a, mul_assoc]

theorem cenMul {A : Type*} [Ring A] (s t : A) (hs : isCentralScalar s)
    (ht : isCentralScalar t) : isCentralScalar (s * t) := by
  intro a
  rw [mul_assoc s t a, ht a, ← mul_assoc s a t, hs a, mul_assoc a s t]

theorem cenOneSub {A : Type*} [Ring A] (s : A) (hs : isCentralScalar s) :
    isCentralScalar (1 - s) := by
  intro a
  rw [sub_mul, mul_sub, one_mul, mul_one, hs a]

theorem flipq {A : Type*} [Ring A] (a b s s' : A) (hs : s' * s = 1) (h : a * b = s * (b * a)) :
    b * a = s' * (a * b) := by
  rw [h, ← mul_assoc, hs, one_mul]

set_option maxHeartbeats 1000000 in
theorem sumEqE {A : Type*} [Ring A] {n : ℕ} (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1))
    (hr : r.val < n) (i : Fin n) (hi : i.val = n - 1 - r.val) :
    (∑ u : Fin (2 * n + 1),
          if hu : r.val < u.val ∧ u.val < n then
            eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
          else 0) = ∑ l : Fin n, if l < i then y l * x l else 0 := by
  have e1 : ∀ u : Fin (2 * n + 1), (if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ else 0) =
      if r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ else 0 := by
    intro u
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun u _ => e1 u), ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun u => (⟨n - 1 - u.val, by omega⟩ : Fin n))
    (fun l => (⟨n - 1 - l.val, by omega⟩ : Fin (2 * n + 1)))
  · intro u hu
    have hu' : r.val < u.val ∧ u.val < n := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show n - 1 - u.val < i.val by omega⟩
  · intro l hl
    have hl' : l.val < i.val := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      show r.val < n - 1 - l.val ∧ n - 1 - l.val < n by omega⟩
  · intro u hu
    have hu' : r.val < u.val ∧ u.val < n := (Finset.mem_filter.mp hu).2
    exact Fin.ext (by show n - 1 - (n - 1 - u.val) = u.val; omega)
  · intro l _
    exact Fin.ext (by show n - 1 - (n - 1 - l.val) = l.val; omega)
  · intro u hu
    have hu' : r.val < u.val ∧ u.val < n := (Finset.mem_filter.mp hu).2
    show eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩ =
      y ⟨n - 1 - u.val, by omega⟩ * x ⟨n - 1 - u.val, by omega⟩
    rw [e_y z0 x y u hu'.2 ⟨n - 1 - u.val, by omega⟩ rfl,
      e_x z0 x y ⟨2 * n - u.val, by omega⟩ (show n < 2 * n - u.val by omega)
        ⟨n - 1 - u.val, by omega⟩ (show n - 1 - u.val = 2 * n - u.val - (n + 1) by omega)]

set_option maxHeartbeats 1000000 in
theorem fwdE {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A) (hq : isCentralScalar q)
    (hqq : q * qInv = 1) (z0 : A) (x y : Fin n → A)
    (h : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y) := by
  unfold satisfiesOddQuantumEuclidean at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hqi := qinvq q qInv hq hqq
  unfold satisfiesSchubertCellB
  refine ⟨fun r s hrs hsum => ?_, fun r hr => ?_⟩
  · have hrs' : r.val < s.val := hrs
    rcases lt_trichotomy r.val n with hr | hr | hr <;>
      rcases lt_trichotomy s.val n with hs | hs | hs
    · obtain ⟨jr, hjr⟩ : ∃ j : Fin n, j.val = n - 1 - r.val := ⟨⟨n - 1 - r.val, by omega⟩, rfl⟩
      obtain ⟨js, hjs⟩ : ∃ j : Fin n, j.val = n - 1 - s.val := ⟨⟨n - 1 - s.val, by omega⟩, rfl⟩
      rw [e_y z0 x y r hr jr hjr, e_y z0 x y s hs js hjs]
      exact h3 js jr (show js.val < jr.val by omega)
    · obtain ⟨jr, hjr⟩ : ∃ j : Fin n, j.val = n - 1 - r.val := ⟨⟨n - 1 - r.val, by omega⟩, rfl⟩
      rw [e_y z0 x y r hr jr hjr, e_z z0 x y s hs]
      exact h2 jr
    · obtain ⟨jr, hjr⟩ : ∃ j : Fin n, j.val = n - 1 - r.val := ⟨⟨n - 1 - r.val, by omega⟩, rfl⟩
      obtain ⟨js, hjs⟩ : ∃ j : Fin n, j.val = s.val - (n + 1) :=
        ⟨⟨s.val - (n + 1), by omega⟩, rfl⟩
      rw [e_y z0 x y r hr jr hjr, e_x z0 x y s hs js hjs]
      exact h4 js jr (fun he => hsum (by have := congrArg Fin.val he; omega))
    · omega
    · omega
    · obtain ⟨js, hjs⟩ : ∃ j : Fin n, j.val = s.val - (n + 1) :=
        ⟨⟨s.val - (n + 1), by omega⟩, rfl⟩
      rw [e_z z0 x y r hr, e_x z0 x y s hs js hjs]
      exact flipq z0 (x js) q qInv hqi (h1 js)
    · omega
    · omega
    · obtain ⟨jr, hjr⟩ : ∃ j : Fin n, j.val = r.val - (n + 1) :=
        ⟨⟨r.val - (n + 1), by omega⟩, rfl⟩
      obtain ⟨js, hjs⟩ : ∃ j : Fin n, j.val = s.val - (n + 1) :=
        ⟨⟨s.val - (n + 1), by omega⟩, rfl⟩
      rw [e_x z0 x y r hr jr hjr, e_x z0 x y s hs js hjs]
      exact flipq (x jr) (x js) q qInv hqi (h5 jr js (show jr.val < js.val by omega))
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, i.val = n - 1 - r.val := ⟨⟨n - 1 - r.val, by omega⟩, rfl⟩
    rw [sumEqE z0 x y r hr i hi,
      e_x z0 x y ⟨2 * n - r.val, by omega⟩ (show n < 2 * n - r.val by omega) i
        (show i.val = 2 * n - r.val - (n + 1) by omega),
      e_y z0 x y r hr i hi, e_z z0 x y ⟨n, by omega⟩ rfl]
    exact h6 i

set_option maxHeartbeats 1000000 in
theorem bwdE {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A) (hq : isCentralScalar q)
    (hqq : q * qInv = 1) (z0 : A) (x y : Fin n → A)
    (h : satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y)) :
    satisfiesOddQuantumEuclidean q qInv lam z0 x y := by
  unfold satisfiesSchubertCellB at h
  obtain ⟨S1, S2⟩ := h
  unfold satisfiesOddQuantumEuclidean
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_,
    fun i => ?_⟩
  · have h0 := S1 ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩ (show n < n + 1 + i.val by omega)
      (show n + (n + 1 + i.val) ≠ 2 * n by omega)
    rw [e_z z0 x y ⟨n, by omega⟩ rfl, e_x z0 x y ⟨n + 1 + i.val, by omega⟩
      (show n < n + 1 + i.val by omega) i (show i.val = n + 1 + i.val - (n + 1) by omega)] at h0
    exact flipq (x i) z0 qInv q hqq h0
  · have h0 := S1 ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩ (show n - 1 - i.val < n by omega)
      (show n - 1 - i.val + n ≠ 2 * n by omega)
    rw [e_z z0 x y ⟨n, by omega⟩ rfl, e_y z0 x y ⟨n - 1 - i.val, by omega⟩
      (show n - 1 - i.val < n by omega) i (show i.val = n - 1 - (n - 1 - i.val) by omega)] at h0
    exact h0
  · have hij' : i.val < j.val := hij
    have h0 := S1 ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
      (show n - 1 - j.val < n - 1 - i.val by omega)
      (show n - 1 - j.val + (n - 1 - i.val) ≠ 2 * n by omega)
    rw [e_y z0 x y ⟨n - 1 - j.val, by omega⟩ (show n - 1 - j.val < n by omega) j
        (show j.val = n - 1 - (n - 1 - j.val) by omega),
      e_y z0 x y ⟨n - 1 - i.val, by omega⟩ (show n - 1 - i.val < n by omega) i
        (show i.val = n - 1 - (n - 1 - i.val) by omega)] at h0
    exact h0
  · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h0 := S1 ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
      (show n - 1 - j.val < n + 1 + i.val by omega)
      (show n - 1 - j.val + (n + 1 + i.val) ≠ 2 * n by omega)
    rw [e_y z0 x y ⟨n - 1 - j.val, by omega⟩ (show n - 1 - j.val < n by omega) j
        (show j.val = n - 1 - (n - 1 - j.val) by omega),
      e_x z0 x y ⟨n + 1 + i.val, by omega⟩ (show n < n + 1 + i.val by omega) i
        (show i.val = n + 1 + i.val - (n + 1) by omega)] at h0
    exact h0
  · have hij' : i.val < j.val := hij
    have h0 := S1 ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
      (show n + 1 + i.val < n + 1 + j.val by omega)
      (show n + 1 + i.val + (n + 1 + j.val) ≠ 2 * n by omega)
    rw [e_x z0 x y ⟨n + 1 + i.val, by omega⟩ (show n < n + 1 + i.val by omega) i
        (show i.val = n + 1 + i.val - (n + 1) by omega),
      e_x z0 x y ⟨n + 1 + j.val, by omega⟩ (show n < n + 1 + j.val by omega) j
        (show j.val = n + 1 + j.val - (n + 1) by omega)] at h0
    exact flipq (x j) (x i) qInv q hqq h0
  · obtain ⟨r, hr⟩ : ∃ r : Fin (2 * n + 1), r.val = n - 1 - i.val :=
      ⟨⟨n - 1 - i.val, by omega⟩, rfl⟩
    have h0 := S2 r (by omega)
    rw [sumEqE z0 x y r (by omega) i (by omega),
      e_x z0 x y ⟨2 * n - r.val, by omega⟩ (show n < 2 * n - r.val by omega) i
        (show i.val = 2 * n - r.val - (n + 1) by omega),
      e_y z0 x y r (by omega) i (by omega), e_z z0 x y ⟨n, by omega⟩ rfl] at h0
    exact h0

theorem part3 {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A) (hq : isCentralScalar q)
    (hqq : q * qInv = 1) :
    (∀ (z0 : A) (x y : Fin n → A),
        satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
        satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y)) ∧
      (∀ (E : Fin (2 * n + 1) → A),
        eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E) ∧
      (∀ (z0 : A) (x y : Fin n → A),
        schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
        schubertToEucX (eucToSchubert z0 x y) = x ∧
        schubertToEucY (eucToSchubert z0 x y) = y) := by
  refine ⟨fun z0 x y => ⟨fun h => fwdE q qInv lam hq hqq z0 x y h,
    fun h => bwdE q qInv lam hq hqq z0 x y h⟩, fun E => ?_, fun z0 x y => ⟨?_, ?_, ?_⟩⟩
  · funext r
    rcases lt_trichotomy r.val n with hr | hr | hr
    · rw [e_y _ _ _ r hr ⟨n - 1 - r.val, by omega⟩ rfl]
      exact congrArg E (Fin.ext (by show n - 1 - (n - 1 - r.val) = r.val; omega))
    · rw [e_z _ _ _ r hr]
      exact congrArg E (Fin.ext (by show n = r.val; omega))
    · rw [e_x _ _ _ r hr ⟨r.val - (n + 1), by omega⟩ rfl]
      exact congrArg E (Fin.ext (by show n + 1 + (r.val - (n + 1)) = r.val; omega))
  · exact e_z z0 x y ⟨n, by omega⟩ rfl
  · funext i
    exact e_x z0 x y ⟨n + 1 + i.val, by omega⟩ (show n < n + 1 + i.val by omega) i
      (show i.val = n + 1 + i.val - (n + 1) by omega)
  · funext i
    exact e_y z0 x y ⟨n - 1 - i.val, by omega⟩ (show n - 1 - i.val < n by omega) i
      (show i.val = n - 1 - (n - 1 - i.val) by omega)

/-! ## Part 4: the quadratic radius is central -/

theorem twoX {A : Type*} [Ring A] (W a b s t : A) (ht : isCentralScalar t)
    (h1 : W * a = s * (a * W)) (h2 : W * b = t * (b * W)) :
    W * (a * b) = s * t * (a * b * W) := by
  calc W * (a * b) = W * a * b := (mul_assoc _ _ _).symm
    _ = s * (a * (W * b)) := by rw [h1]; simp only [mul_assoc]
    _ = s * (a * (t * (b * W))) := by rw [h2]
    _ = s * t * (a * b * W) := by rw [clC t a (b * W) ht]; simp only [mul_assoc]

theorem twoY {A : Type*} [Ring A] (W a b s t : A) (ht : isCentralScalar t)
    (h1 : a * W = s * (W * a)) (h2 : b * W = t * (W * b)) :
    a * b * W = t * s * (W * (a * b)) := by
  calc a * b * W = a * (b * W) := mul_assoc _ _ _
    _ = a * (t * (W * b)) := by rw [h2]
    _ = t * (a * W * b) := by rw [clC t a (W * b) ht, mul_assoc a W b]
    _ = t * (s * (W * a) * b) := by rw [h1]
    _ = t * s * (W * (a * b)) := by simp only [mul_assoc]

theorem pwX_eq {A : Type*} [Ring A] (W Y P Z c lam : A)
    (h6 : W * Y = Y * W + c * P + lam * Z) :
    W * (Y * W) = Y * W * W + 0 + (c * (P * W) + lam * (Z * W)) := by
  rw [← mul_assoc, h6]
  noncomm_ring

theorem pwY_eq {A : Type*} [Ring A] (W X P Z c lam : A) (hc : isCentralScalar c)
    (hlam : isCentralScalar lam) (h6 : X * W = W * X + c * P + lam * Z) :
    W * X * W = W * (W * X) + 0 + (c * (W * P) + lam * (W * Z)) := by
  rw [mul_assoc, h6, mul_add, mul_add, clC c W P hc, clC lam W Z hlam]
  abel

theorem sumX {A : Type*} [Ring A] {n : ℕ} (W : A) (F : Fin n → A) (i : Fin n) (R K : A)
    (pw : ∀ l, W * F l = F l * W + (if l < i then (R - 1) * (F l * W) else 0) +
      (if l = i then K else 0)) :
    W * (∑ l, F l) = (∑ l, F l) * W + (R - 1) * ((∑ l, if l < i then F l else 0) * W) + K := by
  have hP : (R - 1) * ((∑ l, if l < i then F l else 0) * W) =
      ∑ l, if l < i then (R - 1) * (F l * W) else 0 := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs
    · rfl
    · rw [zero_mul, mul_zero]
  rw [hP, Finset.mul_sum, Finset.sum_congr rfl (fun l _ => pw l), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]

theorem sumY {A : Type*} [Ring A] {n : ℕ} (W : A) (F : Fin n → A) (i : Fin n) (R K : A)
    (pw : ∀ l, F l * W = W * F l + (if l < i then (R - 1) * (W * F l) else 0) +
      (if l = i then K else 0)) :
    (∑ l, F l) * W = W * (∑ l, F l) + (R - 1) * (W * ∑ l, if l < i then F l else 0) + K := by
  have hP : (R - 1) * (W * ∑ l, if l < i then F l else 0) =
      ∑ l, if l < i then (R - 1) * (W * F l) else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs
    · rfl
    · rw [mul_zero, mul_zero]
  rw [hP, Finset.sum_mul, Finset.sum_congr rfl (fun l _ => pw l), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]

theorem gen_z {A : Type*} [Ring A] (W Z S lam c : A) (hlam : isCentralScalar lam)
    (hc : isCentralScalar c) (hWZ : W * Z = Z * W) (hWS : W * S = S * W) :
    W * (lam * Z + c * S) = (lam * Z + c * S) * W := by
  rw [mul_add, add_mul, clC lam W Z hlam, clC c W S hc, hWZ, hWS, mul_assoc lam Z W,
    mul_assoc c S W]

theorem gen_x {A : Type*} [Ring A] (W Z S P lam c R : A) (hlam : isCentralScalar lam)
    (hc : isCentralScalar c) (hRl : R * lam = lam * R) (hcR : c = 1 - R)
    (hWZ : W * Z = R * (Z * W))
    (hWS : W * S = S * W + (R - 1) * (P * W) + (c * (P * W) + lam * (Z * W))) :
    W * (lam * Z + c * S) = (lam * Z + c * S) * W := by
  subst hcR
  rw [mul_add, clC lam W Z hlam, clC (1 - R) W S hc, hWZ, hWS]
  have key : lam * (R * (Z * W)) + (1 - R) * (S * W + (R - 1) * (P * W) +
      ((1 - R) * (P * W) + lam * (Z * W))) - (lam * Z + (1 - R) * S) * W =
      (lam * R - R * lam) * (Z * W) := by
    noncomm_ring
  have hd : lam * R - R * lam = 0 := by rw [hRl, sub_self]
  rw [hd, zero_mul] at key
  exact sub_eq_zero.mp key

theorem gen_y {A : Type*} [Ring A] (W Z S P lam c R : A) (hlam : isCentralScalar lam)
    (hc : isCentralScalar c) (hRl : R * lam = lam * R) (hcR : c = 1 - R)
    (hZW : Z * W = R * (W * Z))
    (hSW : S * W = W * S + (R - 1) * (W * P) + (c * (W * P) + lam * (W * Z))) :
    W * (lam * Z + c * S) = (lam * Z + c * S) * W := by
  subst hcR
  rw [mul_add, clC lam W Z hlam, clC (1 - R) W S hc, add_mul, mul_assoc lam Z W,
    mul_assoc (1 - R) S W, hZW, hSW]
  have key : lam * (R * (W * Z)) + (1 - R) * (W * S + (R - 1) * (W * P) +
      ((1 - R) * (W * P) + lam * (W * Z))) - (lam * (W * Z) + (1 - R) * (W * S)) =
      (lam * R - R * lam) * (W * Z) := by
    noncomm_ring
  have hd : lam * R - R * lam = 0 := by rw [hRl, sub_self]
  rw [hd, zero_mul] at key
  exact (sub_eq_zero.mp key).symm

set_option maxHeartbeats 1000000 in
theorem part4 {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqiC : isCentralScalar qInv) (hlam : isCentralScalar lam)
    (hqq : q * qInv = 1) (h : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
      (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
      (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i) := by
  unfold satisfiesOddQuantumEuclidean at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hqi := qinvq q qInv hq hqq
  have hR : isCentralScalar (qInv * qInv) := cenMul _ _ hqiC hqiC
  have hc : isCentralScalar (1 - qInv * qInv) := cenOneSub _ hR
  unfold quantumRadius
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have hS : z0 * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * z0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [twoX z0 (y l) (x l) qInv q hq (h2 l) (h1 l), hqi, one_mul]
    exact gen_z z0 (z0 * z0) _ lam (1 - qInv * qInv) hlam hc (mul_assoc z0 z0 z0).symm hS
  · have hZW : z0 * z0 * y i = qInv * qInv * (y i * (z0 * z0)) :=
      twoY (y i) z0 z0 qInv qInv hqiC (h2 i) (h2 i)
    have pw : ∀ l : Fin n, y l * x l * y i = y i * (y l * x l) +
        (if l < i then (qInv * qInv - 1) * (y i * (y l * x l)) else 0) +
        (if l = i then (1 - qInv * qInv) * (y i * ∑ l : Fin n, if l < i then y l * x l else 0) +
          lam * (y i * (z0 * z0)) else 0) := by
      intro l
      rcases lt_trichotomy l i with hl | hl | hl
      · rw [if_pos hl, if_neg hl.ne,
          twoY (y i) (y l) (x l) qInv qInv hqiC (h3 l i hl) (h4 l i hl.ne)]
        noncomm_ring
      · rw [hl, if_neg (lt_irrefl i), if_pos rfl]
        exact pwY_eq (y i) (x i) _ (z0 * z0) _ lam hc hlam (h6 i)
      · rw [if_neg (not_lt.mpr hl.le), if_neg hl.ne',
          twoY (y i) (y l) (x l) q qInv hqiC (flipq (y i) (y l) qInv q hqq (h3 i l hl))
            (h4 l i hl.ne'), hqi, one_mul, add_zero, add_zero]
    have hSW := sumY (y i) (fun l => y l * x l) i (qInv * qInv) _ pw
    exact gen_y (y i) (z0 * z0) _ _ lam (1 - qInv * qInv) (qInv * qInv) hlam hc
      (hlam _).symm rfl hZW hSW
  · have hWZ : x i * (z0 * z0) = qInv * qInv * (z0 * z0 * x i) :=
      twoX (x i) z0 z0 qInv qInv hqiC (flipq z0 (x i) q qInv hqi (h1 i))
        (flipq z0 (x i) q qInv hqi (h1 i))
    have pw : ∀ l : Fin n, x i * (y l * x l) = y l * x l * x i +
        (if l < i then (qInv * qInv - 1) * (y l * x l * x i) else 0) +
        (if l = i then (1 - qInv * qInv) * ((∑ l : Fin n, if l < i then y l * x l else 0) * x i) +
          lam * (z0 * z0 * x i) else 0) := by
      intro l
      rcases lt_trichotomy l i with hl | hl | hl
      · rw [if_pos hl, if_neg hl.ne,
          twoX (x i) (y l) (x l) qInv qInv hqiC (h4 i l hl.ne')
            (flipq (x l) (x i) q qInv hqi (h5 l i hl))]
        noncomm_ring
      · rw [hl, if_neg (lt_irrefl i), if_pos rfl]
        exact pwX_eq (x i) (y i) _ (z0 * z0) _ lam (h6 i)
      · rw [if_neg (not_lt.mpr hl.le), if_neg hl.ne',
          twoX (x i) (y l) (x l) qInv q hq (h4 i l hl.ne) (h5 i l hl), hqi, one_mul, add_zero,
          add_zero]
    have hWS := sumX (x i) (fun l => y l * x l) i (qInv * qInv) _ pw
    exact gen_x (x i) (z0 * z0) _ _ lam (1 - qInv * qInv) (qInv * qInv) hlam hc
      (hlam _).symm rfl hWZ hWS

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_462348.main :=
  ⟨Sol.part1, fun n r s h => Sol.part2 n r s h,
    fun q qInv lam hq hqq => Sol.part3 q qInv lam hq hqq,
    fun q qInv lam z0 x y hq hqiC hlam hqq h =>
      Sol.part4 q qInv lam z0 x y hq hqiC hlam hqq h⟩
