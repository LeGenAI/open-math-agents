import OMAStatements.S_mo_356334
import Mathlib

namespace Sol
open OMA.S_mo_356334

instance abACG (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add
  nsmul := abNsmul A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := abZsmul A
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

section GModLemmas
variable {G : Grp}

def actH (M : GMod G) (g : G.Carrier) : M.ab.Carrier →+ M.ab.Carrier :=
  AddMonoidHom.mk' (M.act g) (M.act_add g)

theorem act_zero (M : GMod G) (g : G.Carrier) : M.act g 0 = 0 := map_zero (actH M g)

theorem act_neg (M : GMod G) (g : G.Carrier) (x : M.ab.Carrier) :
    M.act g (-x) = -M.act g x := map_neg (actH M g) x

theorem act_add' (M : GMod G) (g : G.Carrier) (x y : M.ab.Carrier) :
    M.act g (x + y) = M.act g x + M.act g y := M.act_add g x y

def fHom {M N : GMod G} (f : GModHom M N) : M.ab.Carrier →+ N.ab.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

end GModLemmas

section CobA
variable {Γ A : Type} [AddCommGroup A]

def cobA (act : Γ → A →+ A) : AddSubgroup (Γ → A) where
  carrier := {c | ∃ m, ∀ g, c g = act g m - m}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, fun g => by rw [Pi.add_apply, hm, hn, map_add]; abel⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨-m, fun g => by rw [Pi.neg_apply, hm, map_neg]; abel⟩

end CobA

section Infl
variable {G Q : Grp}

def cobI (π : GrpQuot G Q) (MQ : GMod Q) : AddSubgroup (G.Carrier → MQ.ab.Carrier) :=
  cobA (fun g => actH MQ (π.toFun g))

abbrev HQ (π : GrpQuot G Q) (MQ : GMod Q) : Type := (G.Carrier → MQ.ab.Carrier) ⧸ cobI π MQ

theorem cohomI_iff (π : GrpQuot G Q) (MQ : GMod Q) (c₁ c₂ : G.Carrier → MQ.ab.Carrier) :
    CohomEq (inflateMod π MQ) c₁ c₂ ↔ ((c₁ : HQ π MQ) = c₂) :=
  (QuotientAddGroup.eq_iff_sub_mem (N := cobI π MQ) (x := c₁) (y := c₂)).symm

theorem infl_cob (π : GrpQuot G Q) (MQ : GMod Q) (cQ : Q.Carrier → MQ.ab.Carrier)
    (h : IsCoboundary MQ cQ) : inflateCocycle π MQ cQ ∈ cobI π MQ := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun g => hm (π.toFun g)⟩

theorem piOne (π : GrpQuot G Q) : π.toFun G.one = Q.one := by
  have hm := π.map_mul G.one G.one
  rw [G.one_mul] at hm
  have hmul := congrArg (Q.mul (Q.inv (π.toFun G.one))) hm
  rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
  exact hmul.symm

theorem part1a (π : GrpQuot G Q) (MQ : GMod Q) (c₁ c₂ : Q.Carrier → MQ.ab.Carrier)
    (h : CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂)) :
    CohomEq MQ c₁ c₂ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := π.surj q
  exact hm g

theorem infl_wd (π : GrpQuot G Q) (MQ : GMod Q) (c : G.Carrier → MQ.ab.Carrier)
    (hc : IsCocycle (inflateMod π MQ) c) (hv : VanishesOnKer π MQ c) (g g' : G.Carrier)
    (h : π.toFun g = π.toFun g') : c g = c g' := by
  have hk : π.toFun (G.mul (G.inv g) g') = Q.one := by
    rw [π.map_mul, ← h, ← π.map_mul, G.inv_mul, piOne π]
  have hg : G.mul g (G.mul (G.inv g) g') = g' := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  have h1 : c (G.mul g (G.mul (G.inv g) g')) =
      c g + MQ.act (π.toFun g) (c (G.mul (G.inv g) g')) := hc g _
  have h0 : c (G.mul (G.inv g) g') = 0 := hv _ hk
  rw [hg, h0, act_zero, add_zero] at h1
  exact h1.symm

theorem part1b_fwd (π : GrpQuot G Q) (MQ : GMod Q) (c : G.Carrier → MQ.ab.Carrier)
    (hc : IsCocycle (inflateMod π MQ) c) (hv : VanishesOnKer π MQ c) :
    ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ := by
  choose s hs using π.surj
  refine ⟨fun q => c (s q), ?_, ?_⟩
  · intro q₁ q₂
    have e : π.toFun (s (Q.mul q₁ q₂)) = π.toFun (G.mul (s q₁) (s q₂)) := by
      rw [hs, π.map_mul, hs, hs]
    have h2 : c (G.mul (s q₁) (s q₂)) = c (s q₁) + MQ.act (π.toFun (s q₁)) (c (s q₂)) :=
      hc (s q₁) (s q₂)
    show c (s (Q.mul q₁ q₂)) = c (s q₁) + MQ.act q₁ (c (s q₂))
    rw [infl_wd π MQ c hc hv _ _ e, h2, hs]
  · funext g
    exact infl_wd π MQ c hc hv g (s (π.toFun g)) (hs (π.toFun g)).symm

theorem part1b_bwd (π : GrpQuot G Q) (MQ : GMod Q) (cQ : Q.Carrier → MQ.ab.Carrier)
    (hcQ : IsCocycle MQ cQ) : VanishesOnKer π MQ (inflateCocycle π MQ cQ) := by
  intro h hh
  show cQ (π.toFun h) = 0
  rw [hh]
  have h1 : cQ (Q.mul Q.one Q.one) = cQ Q.one + MQ.act Q.one (cQ Q.one) := hcQ Q.one Q.one
  rw [Q.one_mul, MQ.act_one] at h1
  have h2 : cQ Q.one + cQ Q.one = cQ Q.one + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel h2

theorem cocI_map (π : GrpQuot G Q) {M N : GMod Q} (f : GModHom M N)
    (c : G.Carrier → M.ab.Carrier) (hc : IsCocycle (inflateMod π M) c) :
    IsCocycle (inflateMod π N) (fun g => f.toFun (c g)) := by
  intro g h
  have e : c (G.mul g h) = c g + M.act (π.toFun g) (c h) := hc g h
  show f.toFun (c (G.mul g h)) = f.toFun (c g) + N.act (π.toFun g) (f.toFun (c h))
  rw [e, ← f.map_act]
  exact f.map_add _ _

theorem cohomI_map (π : GrpQuot G Q) {M N : GMod Q} (f : GModHom M N)
    {c₁ c₂ : G.Carrier → M.ab.Carrier} (h : (c₁ : HQ π M) = c₂) :
    ((fun g => f.toFun (c₁ g) : G.Carrier → N.ab.Carrier) : HQ π N) =
      (fun g => f.toFun (c₂ g) : G.Carrier → N.ab.Carrier) := by
  rw [QuotientAddGroup.eq_iff_sub_mem] at h ⊢
  obtain ⟨m, hm⟩ := h
  refine ⟨f.toFun m, fun g => ?_⟩
  have h1 : c₁ g - c₂ g = M.act (π.toFun g) m - m := hm g
  show f.toFun (c₁ g) - f.toFun (c₂ g) = N.act (π.toFun g) (f.toFun m) - f.toFun m
  rw [← f.map_act]
  show fHom f (c₁ g) - fHom f (c₂ g) = fHom f (M.act (π.toFun g) m) - fHom f m
  rw [← map_sub (fHom f), ← map_sub (fHom f), h1]

def zv (π : GrpQuot G Q) (MQ : GMod Q) : AddSubgroup (G.Carrier → MQ.ab.Carrier) where
  carrier := {c | IsCocycle (inflateMod π MQ) c ∧ VanishesOnKer π MQ c}
  zero_mem' := by
    refine ⟨fun g h => ?_, fun h _ => rfl⟩
    show (0 : MQ.ab.Carrier) = 0 + MQ.act (π.toFun g) 0
    rw [act_zero, add_zero]
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun g h => ?_, fun h hh => ?_⟩
    · have e1 : a (G.mul g h) = a g + MQ.act (π.toFun g) (a h) := ha1 g h
      have e2 : b (G.mul g h) = b g + MQ.act (π.toFun g) (b h) := hb1 g h
      show a (G.mul g h) + b (G.mul g h) = (a g + b g) + MQ.act (π.toFun g) (a h + b h)
      rw [e1, e2, act_add']
      abel
    · have e1 : a h = 0 := ha2 h hh
      have e2 : b h = 0 := hb2 h hh
      show a h + b h = 0
      rw [e1, e2, add_zero]
  neg_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨fun g h => ?_, fun h hh => ?_⟩
    · have e1 : a (G.mul g h) = a g + MQ.act (π.toFun g) (a h) := ha1 g h
      show -a (G.mul g h) = -a g + MQ.act (π.toFun g) (-a h)
      rw [e1, act_neg]
      abel
    · have e1 : a h = 0 := ha2 h hh
      show -a h = 0
      rw [e1, neg_zero]

end Infl

theorem part1 : ∀ (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q),
      (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
        CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
        CohomEq MQ c₁ c₂) ∧
      (∀ c, IsCocycle (inflateMod π MQ) c →
        (VanishesOnKer π MQ c ↔
          ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ)) := by
  intro G Q π MQ
  refine ⟨fun c₁ c₂ _ _ h => part1a π MQ c₁ c₂ h,
    fun c hc => ⟨fun hv => part1b_fwd π MQ c hc hv, ?_⟩⟩
  rintro ⟨cQ, hcQ, rfl⟩
  exact part1b_bwd π MQ cQ hcQ

theorem part2 : ∀ (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int),
      (∀ g, G.mul z g = G.mul g z) →
      (∀ x, M.act z x = abZsmul M.ab lam x) →
      ∀ c, IsCocycle M c →
        IsCoboundary M (mapZsmul M (lam - 1) c) := by
  intro G M z lam hz hact c hc
  refine ⟨c z, fun g => ?_⟩
  have h1 : c (G.mul z g) = c z + M.act z (c g) := hc z g
  have h2 : c (G.mul g z) = c g + M.act g (c z) := hc g z
  rw [hz g, h2, hact] at h1
  have h1' : c g + M.act g (c z) = c z + lam • c g := h1
  show (lam - 1) • c g = M.act g (c z) + -c z
  have h3 : lam • c g = c g + M.act g (c z) - c z := by rw [h1']; abel
  rw [sub_smul, one_smul, h3]
  abel

/-! Generic additive-group lemmas -/

def mulSub (α : Type) [AddCommGroup α] (n : ℕ) : AddSubgroup α where
  carrier := {x | ∃ y, x = n • y}
  zero_mem' := ⟨0, (smul_zero n).symm⟩
  add_mem' := by
    rintro a b ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, (smul_add n y z).symm⟩
  neg_mem' := by
    rintro a ⟨y, rfl⟩
    exact ⟨-y, (smul_neg n y).symm⟩

theorem mulSub_mul_le {α : Type} [AddCommGroup α] (a b : ℕ) :
    mulSub α (a * b) ≤ mulSub α b := by
  rintro x ⟨y, rfl⟩
  exact ⟨a • y, by rw [mul_comm, mul_smul]⟩

theorem mulSub_pow_anti {α : Type} [AddCommGroup α] (ell : ℕ) :
    Antitone (fun k => mulSub α (ell ^ k)) := by
  intro k k' hk
  have e : ell ^ k' = ell ^ (k' - k) * ell ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  show mulSub α (ell ^ k') ≤ mulSub α (ell ^ k)
  rw [e]
  exact mulSub_mul_le _ _

theorem split_coprime (ell : ℕ) : ∀ m : ℕ, 1 ≤ m → ∃ K u : ℕ, Nat.Coprime u ell ∧ m ∣ ell ^ K * u := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hc : Nat.Coprime m ell
    · exact ⟨0, m, hc, by simp⟩
    · obtain ⟨m', hm'⟩ := Nat.gcd_dvd_left m ell
      have hg0 : 0 < Nat.gcd m ell := Nat.gcd_pos_of_pos_left _ hm
      have hg1 : 1 < Nat.gcd m ell := by
        rcases Nat.lt_or_ge 1 (Nat.gcd m ell) with h | h
        · exact h
        · exact absurd (show Nat.gcd m ell = 1 by omega) hc
      have hm'pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h, mul_zero] at hm'; omega
        · exact h
      have hlt : m' < m := by
        rw [hm']
        nlinarith
      obtain ⟨K, u, hu, hdvd⟩ := ih m' hlt hm'pos
      refine ⟨K + 1, u, hu, ?_⟩
      rw [hm']
      calc Nat.gcd m ell * m' ∣ ell * (ell ^ K * u) :=
            Nat.mul_dvd_mul (Nat.gcd_dvd_right m ell) hdvd
        _ = ell ^ (K + 1) * u := by ring

theorem tors_trick {α : Type} [AddCommGroup α] (C : AddSubgroup α) (ell u K e n : ℕ)
    (hcop : Nat.Coprime u ell) (htor : ∀ z ∈ C, ell ^ e • z = 0 → z = 0)
    (hC : ∀ y, (ell ^ K * u) • y ∈ C) (x y : α) (hx : x ∈ C)
    (hxy : ell ^ e • x = ell ^ (K + n + e) • y) : x = ell ^ (K + n) • y := by
  have hz1 : ell ^ e • (x - ell ^ (K + n) • y) = 0 := by
    rw [smul_sub, hxy, ← mul_smul, ← pow_add, show e + (K + n) = K + n + e by omega, sub_self]
  have hz2 : u • (x - ell ^ (K + n) • y) ∈ C := by
    rw [smul_sub]
    refine C.sub_mem (C.nsmul_mem hx u) ?_
    have e1 : u • ell ^ (K + n) • y = (ell ^ K * u) • (ell ^ n • y) := by
      rw [← mul_smul, ← mul_smul, pow_add]
      congr 1
      ring
    rw [e1]
    exact hC _
  have hz3 : u • (x - ell ^ (K + n) • y) = 0 :=
    htor _ hz2 (by rw [smul_comm (ell ^ e) u (x - ell ^ (K + n) • y), hz1, smul_zero])
  have hcop' : Nat.Coprime u (ell ^ e) := Nat.Coprime.pow_right e hcop
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop'
  have hz : x - ell ^ (K + n) • y = 0 := by
    set z := x - ell ^ (K + n) • y
    calc z = ((a * (u : ℤ) + b * ((ell ^ e : ℕ) : ℤ)) : ℤ) • z := by rw [hab, one_smul]
      _ = a • (u • z) + b • (ell ^ e • z) := by
        rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hz3, hz1, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.1 hz

theorem coprime_inter {α : Type} [AddCommGroup α] (a b : ℕ) (hab : Nat.Coprime a b) (x : α)
    (ha : x ∈ mulSub α a) (hb : x ∈ mulSub α b) : x ∈ mulSub α (a * b) := by
  obtain ⟨y, hy⟩ := ha
  obtain ⟨z, hz⟩ := hb
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hab
  have hyA : x = (a : ℤ) • y := by rw [natCast_zsmul]; exact hy
  have hzB : x = (b : ℤ) • z := by rw [natCast_zsmul]; exact hz
  have h1 : (a : ℤ) • x = ((a : ℤ) * b) • z := by rw [mul_smul, ← hzB]
  have h2 : (b : ℤ) • x = ((a : ℤ) * b) • y := by rw [mul_comm, mul_smul, ← hyA]
  refine ⟨s • z + t • y, ?_⟩
  rw [← natCast_zsmul, Nat.cast_mul]
  calc x = (s * a + t * b : ℤ) • x := by rw [hst, one_smul]
    _ = s • ((a : ℤ) • x) + t • ((b : ℤ) • x) := by rw [add_smul, mul_smul, mul_smul]
    _ = ((a : ℤ) * b) • (s • z + t • y) := by
      rw [h1, h2, smul_smul, smul_smul, smul_add, smul_smul, smul_smul, mul_comm s, mul_comm t]

theorem stab {α : Type} [AddCommGroup α] {F : Type} [Finite F] (φ : α → F) (P : AddSubgroup α)
    (hφ : ∀ x y, φ x = φ y → x - y ∈ P) (E : ℕ → AddSubgroup α) (hE : Antitone E)
    (hPE : ∀ N, P ≤ E N) : ∃ N0, ∀ N, E N0 ≤ E N := by
  classical
  let S : ℕ → Set F := fun N => φ '' (E N : Set α)
  have hex : ∃ n, ∃ N, (S N).ncard = n := ⟨_, 0, rfl⟩
  obtain ⟨N0, hN0⟩ := Nat.find_spec hex
  refine ⟨N0, fun N x hx => ?_⟩
  by_cases hN : N ≤ N0
  · exact hE hN hx
  · have hsub : S N ⊆ S N0 := Set.image_mono (SetLike.coe_subset_coe.2 (hE (by omega)))
    have hmin : (S N0).ncard ≤ (S N).ncard := by
      rw [hN0]
      exact Nat.find_min' hex ⟨N, rfl⟩
    have heq : S N = S N0 := Set.eq_of_subset_of_ncard_le hsub hmin
    have hmem : φ x ∈ S N := by
      rw [heq]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hmem
    have h1 := hφ x y hxy.symm
    have h2 : x = (x - y) + y := by abel
    rw [h2]
    exact (E N).add_mem (hPE N h1) hy

theorem konig {α : Type} [AddCommGroup α] (P D : ℕ → AddSubgroup α) (hP : Antitone P)
    (hD : Antitone D) (hstab : ∀ k, ∃ N0, ∀ N, D N0 ⊔ P k ≤ D N ⊔ P k)
    (h4a : ∀ s : ℕ → α, (∀ N, s (N + 1) - s N ∈ P N) → (∀ N, s N ∈ D N) → ∀ N, s N ∈ P N) :
    ∀ m, ∃ N, m ≤ N ∧ D N ≤ P m := by
  choose N0 hN0 using hstab
  have lift : ∀ k x, ∃ x', (∀ N, x ∈ D N ⊔ P k) →
      (∀ N, x' ∈ D N ⊔ P (k + 1)) ∧ x' - x ∈ P k := by
    intro k x
    by_cases hx : ∀ N, x ∈ D N ⊔ P k
    · obtain ⟨d, hd, p, hp, hdp⟩ := AddSubgroup.mem_sup.1 (hx (N0 (k + 1)))
      refine ⟨d, fun _ => ⟨fun N => hN0 (k + 1) N (AddSubgroup.mem_sup_left hd), ?_⟩⟩
      rw [← hdp, sub_add_cancel_left]
      exact (P k).neg_mem hp
    · exact ⟨x, fun h => absurd h hx⟩
  choose L hL using lift
  intro m
  have key : ∀ s0, (∀ N, s0 ∈ D N ⊔ P m) → s0 ∈ P m := by
    intro s0 hs0
    let u : ℕ → α := fun j => Nat.rec (motive := fun _ => α) s0 (fun j uj => L (m + j) uj) j
    have hu0 : u 0 = s0 := rfl
    have hu1 : ∀ j, u (j + 1) = L (m + j) (u j) := fun j => rfl
    have hS : ∀ j, ∀ N, u j ∈ D N ⊔ P (m + j) := by
      intro j
      induction j with
      | zero => rw [hu0]; exact hs0
      | succ j ih => rw [hu1]; exact (hL (m + j) (u j) ih).1
    have hdiff : ∀ j, u (j + 1) - u j ∈ P (m + j) := fun j => by
      rw [hu1]
      exact (hL (m + j) (u j) (hS j)).2
    have ht : ∀ k N, u (k - m) ∈ D N ⊔ P k := by
      intro k N
      by_cases hk : k ≤ m
      · rw [show k - m = 0 by omega, hu0]
        exact sup_le_sup_left (hP hk) (D N) (hs0 N)
      · have h1 := hS (k - m) N
        rwa [show m + (k - m) = k by omega] at h1
    have htd : ∀ k, u (k + 1 - m) - u (k - m) ∈ P k := by
      intro k
      by_cases hk : k < m
      · rw [show k + 1 - m = 0 by omega, show k - m = 0 by omega, sub_self]
        exact (P k).zero_mem
      · have h1 := hdiff (k - m)
        rwa [show m + (k - m) = k by omega, show k - m + 1 = k + 1 - m by omega] at h1
    have hd : ∀ k, ∃ d, d ∈ D k ∧ d - u (k - m) ∈ P k := by
      intro k
      obtain ⟨d, hd, p, hp, hdp⟩ := AddSubgroup.mem_sup.1 (ht k k)
      refine ⟨d, hd, ?_⟩
      rw [← hdp, sub_add_cancel_left]
      exact (P k).neg_mem hp
    choose d hdD hdP using hd
    have hseq : ∀ N, d (N + 1) - d N ∈ P N := by
      intro N
      have e : d (N + 1) - d N = (d (N + 1) - u (N + 1 - m)) + (u (N + 1 - m) - u (N - m))
          - (d N - u (N - m)) := by abel
      rw [e]
      exact (P N).sub_mem ((P N).add_mem (hP (Nat.le_succ N) (hdP (N + 1))) (htd N)) (hdP N)
    have hall := h4a d hseq hdD
    have e : s0 = d m - (d m - u (m - m)) := by rw [Nat.sub_self, hu0]; abel
    rw [e]
    exact (P m).sub_mem (hall m) (hdP m)
  refine ⟨max m (N0 m), le_max_left _ _, fun x hx => key x (fun N => hN0 m N ?_)⟩
  exact AddSubgroup.mem_sup_left (hD (le_max_right _ _) hx)

/-! The concrete group `FGAb r ds` -/

instance fgNeZero {ds : List ℕ} [h : Fact (∀ j : Fin ds.length, 0 < ds.get j)]
    (j : Fin ds.length) : NeZero (ds.get j) := ⟨(h.out j).ne'⟩

section FG
variable {r : ℕ} {ds : List ℕ} [Fact (∀ j : Fin ds.length, 0 < ds.get j)]
  (hpos : ∀ j : Fin ds.length, 0 < ds.get j)

theorem fg_add (x y : FGAb r ds) : fgAdd hpos x y = x + y :=
  Prod.ext rfl (funext fun _ => Fin.ext rfl)

theorem fg_zero : fgZero hpos = (0 : FGAb r ds) :=
  Prod.ext rfl (funext fun _ => Fin.ext rfl)

theorem fg_neg (x : FGAb r ds) : fgNeg hpos x = -x :=
  Prod.ext rfl (funext fun _ => Fin.ext rfl)

theorem fg_nsmul (k : ℕ) (x : FGAb r ds) : fgNsmul hpos k x = k • x := by
  induction k with
  | zero =>
    rw [zero_nsmul]
    refine Prod.ext (funext fun i => ?_) (funext fun j => Fin.ext ?_)
    · show ((0 : ℕ) : ℤ) * x.1 i = 0
      simp
    · show (0 * (x.2 j).val) % ds.get j = 0
      simp
  | succ k ih =>
    rw [succ_nsmul, ← ih]
    refine Prod.ext (funext fun i => ?_) (funext fun j => Fin.ext ?_)
    · show ((k + 1 : ℕ) : ℤ) * x.1 i = (k : ℤ) * x.1 i + x.1 i
      push_cast
      ring
    · show ((k + 1) * (x.2 j).val) % ds.get j =
        ((k * (x.2 j).val) % ds.get j + (x.2 j).val) % ds.get j
      rw [add_one_mul]
      exact ((Nat.mod_modEq (k * (x.2 j).val) (ds.get j)).add_right _).symm

theorem fgMulSub_iff (n : ℕ) (x : FGAb r ds) :
    fgMulSub hpos n x ↔ x ∈ mulSub (FGAb r ds) n :=
  ⟨fun ⟨y, hy⟩ => ⟨y, by rw [hy, fg_nsmul]⟩, fun ⟨y, hy⟩ => ⟨y, by rw [hy, fg_nsmul]⟩⟩

def fgSub (C : FGSubgroup r hpos) : AddSubgroup (FGAb r ds) where
  carrier := {x | C.mem x}
  zero_mem' := by
    show C.mem 0
    rw [← fg_zero hpos]
    exact C.zero_mem
  add_mem' := by
    intro a b ha hb
    show C.mem (a + b)
    rw [← fg_add hpos]
    exact C.add_mem ha hb
  neg_mem' := by
    intro a ha
    show C.mem (-a)
    rw [← fg_neg hpos]
    exact C.neg_mem ha

theorem htor_of (ell : ℕ) (Ctors : FGSubgroup r hpos)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos) (e : ℕ) :
    ∀ z ∈ fgSub hpos Ctors, ell ^ e • z = 0 → z = 0 := by
  intro z hz hz0
  have h := hsep z ⟨e, by rw [fg_nsmul, fg_zero]; exact hz0⟩ hz
  rwa [fg_zero] at h

theorem color_ok (hp : ∀ j : Fin ds.length, 0 < ds.get j) (ell k : ℕ) (x y : FGAb r ds)
    (h : ((fun i => ((x.1 i : ℤ) : ZMod (ell ^ k))), x.2) =
      ((fun i => ((y.1 i : ℤ) : ZMod (ell ^ k))), y.2)) :
    x - y ∈ mulSub (FGAb r ds) (ell ^ k) := by
  have h1 : ∀ i, ((x.1 i : ℤ) : ZMod (ell ^ k)) = ((y.1 i : ℤ) : ZMod (ell ^ k)) :=
    fun i => congrFun (congrArg Prod.fst h) i
  have h2 : x.2 = y.2 := by
    have h3 := congrArg Prod.snd h
    exact h3
  have hd : ∀ i, ((ell ^ k : ℕ) : ℤ) ∣ y.1 i - x.1 i :=
    fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h1 i)
  choose w hw using hd
  refine ⟨(((fun i => -w i), 0) : FGAb r ds), ?_⟩
  rw [← fg_nsmul hp]
  refine Prod.ext (funext fun i => ?_) (funext fun j => Fin.ext ?_)
  · show x.1 i - y.1 i = ((ell ^ k : ℕ) : ℤ) * (-w i)
    rw [mul_neg, ← hw i]
    ring
  · show ((x - y).2 j).val =
      ((ell ^ k) * ((0 : (j : Fin ds.length) → Fin (ds.get j)) j).val) % ds.get j
    rw [Prod.snd_sub, h2, sub_self]
    show ((0 : Fin (ds.get j)) : ℕ) = (ell ^ k * ((0 : Fin (ds.get j)) : ℕ)) % ds.get j
    rw [Fin.val_zero, mul_zero, Nat.zero_mod]

end FG

section Kummer
variable {r : ℕ} {ds : List ℕ} [Fact (∀ j : Fin ds.length, 0 < ds.get j)]
  {hpos : ∀ j : Fin ds.length, 0 < ds.get j} {ell : ℕ} {Gk Gl : Grp} {π : GrpQuot Gk Gl}

def kbar (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) : FGAb r ds →+ HQ π (K.torsMod N) :=
  AddMonoidHom.mk'
    (fun x => ((K.kummer N x : Gk.Carrier → (K.torsMod N).ab.Carrier) : HQ π (K.torsMod N)))
    (fun x y => by
      have h := (cohomI_iff π (K.torsMod N) _ _).1 (K.kummer_add N x y)
      rw [fg_add] at h
      beta_reduce
      rw [← QuotientAddGroup.mk_add]
      exact h)

theorem kbar_apply (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) (x : FGAb r ds) :
    kbar K N x = ((K.kummer N x : Gk.Carrier → (K.torsMod N).ab.Carrier) : HQ π (K.torsMod N)) :=
  rfl

theorem kbar_eq_zero (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) (x : FGAb r ds) :
    kbar K N x = 0 ↔ x ∈ mulSub (FGAb r ds) (ell ^ N) := by
  have e : ((fun _ => (K.torsMod N).ab.zero : Gk.Carrier → (K.torsMod N).ab.Carrier) :
      HQ π (K.torsMod N)) = 0 := QuotientAddGroup.mk_zero _
  rw [← fgMulSub_iff hpos, ← K.kummer_ker N x, cohomI_iff, kbar_apply, e]

theorem kbar_eq_iff (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) (x y : FGAb r ds) :
    kbar K N x = kbar K N y ↔ x - y ∈ mulSub (FGAb r ds) (ell ^ N) := by
  rw [← sub_eq_zero, ← map_sub, kbar_eq_zero]

def congSub (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) : AddSubgroup (FGAb r ds) :=
  (AddSubgroup.map (QuotientAddGroup.mk' (cobI π (K.torsMod N))) (zv π (K.torsMod N))).comap
    (kbar K N)

theorem mem_congSub (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) (x : FGAb r ds) :
    x ∈ congSub K N ↔ InCongLevel K N x := by
  unfold congSub
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_map]
  constructor
  · rintro ⟨c, ⟨hc1, hc2⟩, hc⟩
    exact ⟨c, hc1, hc2, (cohomI_iff π _ _ _).2 hc.symm⟩
  · rintro ⟨c, hc1, hc2, hc3⟩
    exact ⟨c, ⟨hc1, hc2⟩, ((cohomI_iff π _ _ _).1 hc3).symm⟩

theorem congSub_succ (K : KummerSystem r hpos ell Gk Gl π) (N : ℕ) :
    congSub K (N + 1) ≤ congSub K N := by
  intro x hx
  rw [mem_congSub] at hx ⊢
  obtain ⟨c, hc1, hc2, hc3⟩ := hx
  refine ⟨fun g => (K.proj N).toFun (c g), cocI_map π (K.proj N) c hc1, ?_, ?_⟩
  · intro h hh
    show (K.proj N).toFun (c h) = (K.torsMod N).ab.zero
    have e : c h = 0 := hc2 h hh
    rw [e]
    exact map_zero (fHom (K.proj N))
  · rw [cohomI_iff] at hc3 ⊢
    rw [← (cohomI_iff π _ _ _).1 (K.kummer_compat N x)]
    exact cohomI_map π (K.proj N) hc3

theorem part4a_core (K : KummerSystem r hpos ell Gk Gl π) (Ctors : FGSubgroup r hpos)
    (hfin : IsFiniteIndex hpos Ctors)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (hH : H1MonodromyTorsion K) (seq : ℕ → FGAb r ds)
    (hseq : ∀ N, seq (N + 1) - seq N ∈ mulSub (FGAb r ds) (ell ^ N))
    (hD : ∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) :
    ∀ N, seq N ∈ mulSub (FGAb r ds) (ell ^ N) := by
  have hD' : ∀ N, ∃ c : Gk.Carrier → (K.torsMod N).ab.Carrier,
      IsCocycle (inflateMod π (K.torsMod N)) c ∧ VanishesOnKer π (K.torsMod N) c ∧
      CohomEq (inflateMod π (K.torsMod N)) (K.kummer N (seq N)) c := fun N => (hD N).1
  choose c hc1 hc2 hc3 using hD'
  choose fQ hfQ1 hfQ2 using fun N => part1b_fwd π (K.torsMod N) (c N) (hc1 N) (hc2 N)
  have hcompat : ∀ N, CohomEq (K.torsMod N) (fun q => (K.proj N).toFun (fQ (N + 1) q)) (fQ N) := by
    intro N
    apply part1a π (K.torsMod N)
    rw [cohomI_iff]
    have e1 : inflateCocycle π (K.torsMod N) (fun q => (K.proj N).toFun (fQ (N + 1) q)) =
        fun g => (K.proj N).toFun (c (N + 1) g) := by
      rw [hfQ2 (N + 1)]
      rfl
    rw [e1, ← hfQ2 N, cohomI_map π (K.proj N) ((cohomI_iff π _ _ _).1 (hc3 (N + 1))).symm,
      (cohomI_iff π _ _ _).1 (K.kummer_compat N (seq (N + 1))),
      ← (cohomI_iff π _ _ _).1 (hc3 N)]
    exact (kbar_eq_iff K N _ _).2 (hseq N)
  obtain ⟨e, he⟩ := hH fQ hfQ1 hcompat
  have hk : ∀ N, ell ^ e • seq N ∈ mulSub (FGAb r ds) (ell ^ N) := by
    intro N
    refine (kbar_eq_zero K N _).1 ?_
    rw [map_nsmul, kbar_apply, (cohomI_iff π _ _ _).1 (hc3 N), ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, hfQ2 N]
    exact infl_cob π _ _ (he N)
  obtain ⟨m, hm1, hm⟩ := hfin
  obtain ⟨K0, u, hu, hdvd⟩ := split_coprime ell m hm1
  have hC : ∀ y, (ell ^ K0 * u) • y ∈ fgSub hpos Ctors := by
    intro y
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, mul_smul]
    exact hm _ ⟨t • y, (fg_nsmul hpos _ _).symm⟩
  intro N
  obtain ⟨y, hy⟩ := hk (K0 + N + e)
  have hxN := tors_trick (fgSub hpos Ctors) ell u K0 e N hu (htor_of hpos ell Ctors hsep e) hC
    (seq (K0 + N + e)) y (hD (K0 + N + e)).2 hy
  have htel : ∀ j, seq (N + j) - seq N ∈ mulSub (FGAb r ds) (ell ^ N) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, sub_self]
      exact zero_mem _
    | succ j ih =>
      have h1 : seq (N + j + 1) - seq (N + j) ∈ mulSub (FGAb r ds) (ell ^ N) :=
        mulSub_pow_anti ell (Nat.le_add_right N j) (hseq (N + j))
      rw [← Nat.add_assoc]
      have e2 : seq (N + j + 1) - seq N =
          (seq (N + j + 1) - seq (N + j)) + (seq (N + j) - seq N) := by abel
      rw [e2]
      exact add_mem h1 ih
  have h2 := htel (K0 + e)
  rw [show N + (K0 + e) = K0 + N + e by omega] at h2
  have h3 : seq (K0 + N + e) ∈ mulSub (FGAb r ds) (ell ^ N) := by
    rw [hxN]
    exact ⟨ell ^ K0 • y, by rw [← mul_smul, ← pow_add, Nat.add_comm N K0]⟩
  have e3 : seq N = seq (K0 + N + e) - (seq (K0 + N + e) - seq N) := by abel
  rw [e3]
  exact sub_mem h3 h2

end Kummer

theorem part3 : ∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π),
      (∀ seq, IsEllAdicElem hpos ell seq →
        ∃ e : Nat, ∀ N, IsCoboundary (inflateMod π (K.torsMod N))
          (mapNsmul (inflateMod π (K.torsMod N)) (ell ^ e) (K.kummer N (seq N)))) →
      r = 0 := by
  intro r ds hpos ell hl Gk Gl π K h
  haveI : Fact (∀ j : Fin ds.length, 0 < ds.get j) := ⟨hpos⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exact hr
  exfalso
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let x0 : FGAb (r' + 1) ds := (fun _ => 1, 0)
  obtain ⟨e, he⟩ := h (fun _ => x0) (fun N => by
    show fgMulSub hpos (ell ^ N) (fgAdd hpos x0 (fgNeg hpos x0))
    rw [fg_neg, fg_add, add_neg_cancel]
    exact ⟨0, by rw [fg_nsmul, smul_zero]⟩)
  have hk : kbar K (e + 1) (ell ^ e • x0) = 0 := by
    rw [map_nsmul, kbar_apply, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact he (e + 1)
  rw [kbar_eq_zero] at hk
  obtain ⟨y, hy⟩ := hk
  have hy' : fgNsmul hpos (ell ^ e) x0 = fgNsmul hpos (ell ^ (e + 1)) y := by
    rw [fg_nsmul, fg_nsmul]
    exact hy
  have h0 : ((ell ^ e : ℕ) : ℤ) * 1 = ((ell ^ (e + 1) : ℕ) : ℤ) * y.1 0 :=
    congrArg (fun z : FGAb (r' + 1) ds => z.1 0) hy'
  push_cast at h0
  have h2 : (ell : ℤ) ^ e * (1 - (ell : ℤ) * y.1 0) = 0 := by linear_combination h0
  have hne : (ell : ℤ) ≠ 0 := by exact_mod_cast (show ell ≠ 0 by omega)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact pow_ne_zero e hne h3
  · have h4 : (ell : ℤ) * y.1 0 = 1 := by linarith
    have h5 := Int.eq_one_of_mul_eq_one_right (by positivity) h4
    omega

theorem isPrime_of {p : ℕ} (hp : Nat.Prime p) : IsPrime p := by
  refine ⟨hp.two_le, fun a b hab => ?_⟩
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab⟩ with h | h
  · exact Or.inl h
  · right
    rw [h] at hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; exact hab.symm)

theorem part4 : ∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
      (Ctors : FGSubgroup r hpos),
      IsFiniteIndex hpos Ctors →
      (∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos) →
      (H1MonodromyTorsion K →
        (∀ seq, IsEllAdicElem hpos ell seq →
          (∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) →
          EllAdicEq hpos ell seq (fun _ => fgZero hpos)) ∧
        (∀ m : Nat, ∃ N : Nat, m ≤ N ∧
          ∀ x, InCongLevel K N x → Ctors.mem x → fgMulSub hpos (ell ^ m) x)) ∧
      (∀ (c b d : Nat), Nat.gcd d ell = 1 →
        (∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x) →
        (∀ N f, IsCocycle (K.torsMod N) f →
          IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ c) f)) →
        ∀ m x, InCongLevel K (m + b + c) x → Ctors.mem x → fgMulSub hpos (ell ^ m) x) := by
  intro r ds hpos ell hl Gk Gl π K Ctors hfin hsep
  haveI : Fact (∀ j : Fin ds.length, 0 < ds.get j) := ⟨hpos⟩
  refine ⟨fun hH => ⟨?_, ?_⟩, ?_⟩
  · intro seq hseq hD
    have hseq' : ∀ N, seq (N + 1) - seq N ∈ mulSub (FGAb r ds) (ell ^ N) := fun N => by
      have h := hseq N
      rw [fg_neg, fg_add, ← sub_eq_add_neg, fgMulSub_iff] at h
      exact h
    have h := part4a_core K Ctors hfin hsep hH seq hseq' hD
    intro N
    show fgMulSub hpos (ell ^ N) (fgAdd hpos (seq N) (fgNeg hpos (fgZero hpos)))
    rw [fg_zero, fg_neg, neg_zero, fg_add, add_zero, fgMulSub_iff]
    exact h N
  · have hDanti : Antitone (fun N => congSub K N ⊓ fgSub hpos Ctors) :=
      antitone_nat_of_succ_le (fun N => inf_le_inf_right _ (congSub_succ K N))
    have hPanti : Antitone (fun k => mulSub (FGAb r ds) (ell ^ k)) := mulSub_pow_anti ell
    have hstab : ∀ k, ∃ N0, ∀ N,
        (congSub K N0 ⊓ fgSub hpos Ctors) ⊔ mulSub (FGAb r ds) (ell ^ k) ≤
          (congSub K N ⊓ fgSub hpos Ctors) ⊔ mulSub (FGAb r ds) (ell ^ k) := by
      intro k
      haveI : NeZero (ell ^ k) := ⟨pow_ne_zero _ (by omega)⟩
      exact stab (fun x : FGAb r ds => ((fun i => ((x.1 i : ℤ) : ZMod (ell ^ k))), x.2))
        (mulSub (FGAb r ds) (ell ^ k)) (color_ok hpos ell k)
        (fun N => (congSub K N ⊓ fgSub hpos Ctors) ⊔ mulSub (FGAb r ds) (ell ^ k))
        (fun a b hab => sup_le_sup_right (hDanti hab) _) (fun N => le_sup_right)
    have h4a : ∀ s : ℕ → FGAb r ds, (∀ N, s (N + 1) - s N ∈ mulSub (FGAb r ds) (ell ^ N)) →
        (∀ N, s N ∈ congSub K N ⊓ fgSub hpos Ctors) →
        ∀ N, s N ∈ mulSub (FGAb r ds) (ell ^ N) :=
      fun s hs hD => part4a_core K Ctors hfin hsep hH s hs (fun N =>
        ⟨(mem_congSub K N (s N)).1 (AddSubgroup.mem_inf.1 (hD N)).1,
          (AddSubgroup.mem_inf.1 (hD N)).2⟩)
    intro m
    obtain ⟨N, hmN, hN⟩ := konig (fun k => mulSub (FGAb r ds) (ell ^ k))
      (fun N => congSub K N ⊓ fgSub hpos Ctors) hPanti hDanti hstab h4a m
    refine ⟨N, hmN, fun x hx hxC => ?_⟩
    rw [fgMulSub_iff]
    exact hN (AddSubgroup.mem_inf.2 ⟨(mem_congSub K N x).2 hx, hxC⟩)
  · intro c b d hd hb hc m x hx hxC
    obtain ⟨f, hf1, hf2, hf3⟩ := hx
    obtain ⟨fQ, hfQ1, rfl⟩ := part1b_fwd π _ f hf1 hf2
    have hk : ell ^ c • x ∈ mulSub (FGAb r ds) (ell ^ (m + b + c)) := by
      refine (kbar_eq_zero K _ _).1 ?_
      rw [map_nsmul, kbar_apply, (cohomI_iff π _ _ _).1 hf3, ← QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.eq_zero_iff]
      exact infl_cob π _ _ (hc _ fQ hfQ1)
    obtain ⟨y, hy⟩ := hk
    have hC : ∀ z, (ell ^ b * d) • z ∈ fgSub hpos Ctors :=
      fun z => hb _ ⟨z, (fg_nsmul hpos _ _).symm⟩
    have hxy := tors_trick (fgSub hpos Ctors) ell d b c m hd (htor_of hpos ell Ctors hsep c) hC
      x y hxC (by rw [hy, show m + b + c = b + m + c by omega])
    rw [fgMulSub_iff]
    exact ⟨ell ^ b • y, by rw [hxy, ← mul_smul, ← pow_add, Nat.add_comm m b]⟩

theorem part5 : ∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (Cong : FGSubgroup r hpos → Prop),
      (∀ C, Cong C → IsFiniteIndex hpos C) →
      (∀ C₁ C₂, Cong C₁ → Cong C₂ →
        ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x) →
      (∀ (ell e : Nat), IsPrime ell → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x) →
      ∀ U : FGSubgroup r hpos,
        IsFiniteIndex hpos U ↔ ∃ C, Cong C ∧ ∀ x, C.mem x → U.mem x := by
  intro r ds hpos Cong hfi hint hpp U
  haveI : Fact (∀ j : Fin ds.length, 0 < ds.get j) := ⟨hpos⟩
  have key : ∀ m : ℕ, 1 ≤ m → ∃ C, Cong C ∧ ∀ x, C.mem x → x ∈ mulSub (FGAb r ds) m := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p n hp _ =>
      intro _
      obtain ⟨C, hC, hCx⟩ := hpp p n (isPrime_of hp)
      exact ⟨C, hC, fun x hx => (fgMulSub_iff hpos _ _).1 (hCx x hx)⟩
    | zero =>
      intro h
      omega
    | one =>
      intro _
      obtain ⟨C, hC, -⟩ := hpp 2 0 (isPrime_of Nat.prime_two)
      exact ⟨C, hC, fun x _ => ⟨x, (one_smul ℕ x).symm⟩⟩
    | coprime a b ha hb hab iha ihb =>
      intro _
      obtain ⟨C₁, hC₁, h₁⟩ := iha (by omega)
      obtain ⟨C₂, hC₂, h₂⟩ := ihb (by omega)
      obtain ⟨C₃, hC₃, h₃⟩ := hint C₁ C₂ hC₁ hC₂
      exact ⟨C₃, hC₃, fun x hx => coprime_inter a b hab x (h₁ x (h₃ x hx).1) (h₂ x (h₃ x hx).2)⟩
  constructor
  · rintro ⟨m, hm1, hm⟩
    obtain ⟨C, hC, hCx⟩ := key m hm1
    exact ⟨C, hC, fun x hx => hm x ((fgMulSub_iff hpos _ _).2 (hCx x hx))⟩
  · rintro ⟨C, hC, hCU⟩
    obtain ⟨m, hm1, hm⟩ := hfi C hC
    exact ⟨m, hm1, fun x hx => hCU x (hm x hx)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_356334.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4, Sol.part5⟩
