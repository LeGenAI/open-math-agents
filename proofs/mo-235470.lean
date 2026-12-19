import OMAStatements.S_mo_235470
import Mathlib

namespace Sol

open OMA.S_mo_235470

noncomputable section

/-! Generic facts about multiplicative maps -/

theorem fun_one {A B : Type} {iA : Group A} {iB : Group B} (f : A → B)
    (fm : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by rw [← fm, one_mul, mul_one]
  exact mul_left_cancel h

theorem fun_inv {A B : Type} {iA : Group A} {iB : Group B} (f : A → B)
    (fm : ∀ x y, f (x * y) = f x * f y) (x : A) : f x⁻¹ = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← fm, inv_mul_cancel, fun_one f fm]

theorem gh_one {A B : Type} {iA : Group A} {iB : Group B} (f : GroupHom A B) :
    f.toFun 1 = 1 := fun_one f.toFun f.map_mul

theorem gh_inv {A B : Type} {iA : Group A} {iB : Group B} (f : GroupHom A B) (x : A) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := fun_inv f.toFun f.map_mul x

theorem gh_mul {A B : Type} {iA : Group A} {iB : Group B} (f : GroupHom A B) (x y : A) :
    f.toFun (x * y) = f.toFun x * f.toFun y := f.map_mul x y

def toMH {A B : Type} {iA : Group A} {iB : Group B} (f : GroupHom A B) : A →* B :=
  MonoidHom.mk' f.toFun f.map_mul

def trivHom {A B : Type} (iA : Group A) (iB : Group B) : GroupHom A B :=
  ⟨fun _ => 1, fun _ _ => (mul_one 1).symm⟩

/-! Quotient groups on `Quot r` -/

structure NSub (A : Type) [Group A] where
  P : A → Prop
  one : P 1
  mul : ∀ {x y : A}, P x → P y → P (x * y)
  inv : ∀ {x : A}, P x → P x⁻¹
  conj : ∀ (z : A) {x : A}, P x → P (z * x * z⁻¹)

section Q

variable {A : Type} {iA : Group A} (N : NSub A) (r : A → A → Prop)
  (hr : ∀ x y, r x y ↔ N.P (x⁻¹ * y))

def qGroup : Group (Quot r) where
  mul := Quot.map₂ (fun a b => a * b)
    (fun a b₁ b₂ h => (hr _ _).mpr (by
      show N.P ((a * b₁)⁻¹ * (a * b₂))
      rw [show (a * b₁)⁻¹ * (a * b₂) = b₁⁻¹ * b₂ by group]
      exact (hr _ _).mp h))
    (fun a₁ a₂ b h => (hr _ _).mpr (by
      show N.P ((a₁ * b)⁻¹ * (a₂ * b))
      rw [show (a₁ * b)⁻¹ * (a₂ * b) = b⁻¹ * (a₁⁻¹ * a₂) * b⁻¹⁻¹ by group]
      exact N.conj b⁻¹ ((hr _ _).mp h)))
  one := Quot.mk r 1
  inv := Quot.map (fun a => a⁻¹) (fun ⦃a b⦄ h => (hr _ _).mpr (by
      show N.P (a⁻¹⁻¹ * b⁻¹)
      rw [show a⁻¹⁻¹ * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ by group]
      exact N.conj a (N.inv ((hr _ _).mp h))))
  mul_assoc := by
    intro x y z
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    obtain ⟨c, rfl⟩ := Quot.exists_rep z
    exact congrArg (Quot.mk r) (mul_assoc a b c)
  one_mul := by
    intro x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk r) (one_mul a)
  mul_one := by
    intro x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk r) (mul_one a)
  inv_mul_cancel := by
    intro x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk r) (inv_mul_cancel a)

include hr in
theorem qeq {a b : A} : Quot.mk r a = Quot.mk r b ↔ N.P (a⁻¹ * b) := by
  constructor
  · intro h
    let g : Quot r → Prop := Quot.lift (fun c => N.P (a⁻¹ * c)) (fun c d hcd => by
      have hcd' := (hr c d).mp hcd
      apply propext
      constructor
      · intro hc
        rw [show a⁻¹ * d = (a⁻¹ * c) * (c⁻¹ * d) by group]
        exact N.mul hc hcd'
      · intro hd
        rw [show a⁻¹ * c = (a⁻¹ * d) * (c⁻¹ * d)⁻¹ by group]
        exact N.mul hd (N.inv hcd'))
    have h1 : g (Quot.mk r a) := by
      show N.P (a⁻¹ * a)
      rw [inv_mul_cancel]
      exact N.one
    rw [h] at h1
    exact h1
  · intro h
    exact Quot.sound ((hr a b).mpr h)

include hr in
theorem qone_iff {a : A} : Quot.mk r a = Quot.mk r 1 ↔ N.P a := by
  rw [qeq N r hr, mul_one]
  constructor
  · intro h
    have h2 := N.inv h
    rwa [inv_inv] at h2
  · intro h
    exact N.inv h

include hr in
theorem qone_iff' {a : A} : Quot.mk r a = (qGroup N r hr).one ↔ N.P a :=
  qone_iff N r hr

def qhom {A' : Type} {iA' : Group A'} (N' : NSub A') (r' : A' → A' → Prop)
    (hr' : ∀ x y, r' x y ↔ N'.P (x⁻¹ * y)) (f : A → A')
    (fm : ∀ x y, f (x * y) = f x * f y) (fN : ∀ x, N.P x → N'.P (f x)) :
    @GroupHom (Quot r) (Quot r') (qGroup N r hr) (qGroup N' r' hr') :=
  @GroupHom.mk (Quot r) (Quot r') (qGroup N r hr) (qGroup N' r' hr')
    (Quot.lift (fun a => Quot.mk r' (f a)) (fun a b h => (qeq N' r' hr').mpr (by
      rw [← fun_inv f fm, ← fm]
      exact fN _ ((hr a b).mp h))))
    (by
      intro x y
      obtain ⟨a, rfl⟩ := Quot.exists_rep x
      obtain ⟨b, rfl⟩ := Quot.exists_rep y
      exact congrArg (Quot.mk r') (fm a b))

end Q

/-! Face/degeneracy identities in a simplicial group -/

section SG

variable {S : SimplicialGroup}

theorem d0s0 {n : Nat} {h : 0 ≤ n + 1} {h' : 0 ≤ n} (x : S.G n) :
    (S.d n 0 h).toFun ((S.s n 0 h').toFun x) = x := S.d_s_eq n 0 h' x

theorem d1s0 {n : Nat} {h : 1 ≤ n + 1} {h' : 0 ≤ n} (x : S.G n) :
    (S.d n 1 h).toFun ((S.s n 0 h').toFun x) = x := S.d_s_succ n 0 h' x

theorem dis0 {m i : Nat} {h : i ≤ m + 1 + 1} {h' : 0 ≤ m + 1} (h2 : 2 ≤ i) (x : S.G (m + 1)) :
    (S.d (m + 1) i h).toFun ((S.s (m + 1) 0 h').toFun x) =
      (S.s m 0 (Nat.zero_le m)).toFun ((S.d m (i - 1) (by omega)).toFun x) :=
  S.d_s_gt m i 0 h h' (by omega) x

theorem d2s0 {m : Nat} {h : 2 ≤ m + 1 + 1} {h' : 0 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 2 h).toFun ((S.s (m + 1) 0 h').toFun x) =
      (S.s m 0 (Nat.zero_le m)).toFun ((S.d m 1 (by omega)).toFun x) :=
  S.d_s_gt m 2 0 h h' (by omega) x

theorem d3s0 {m : Nat} {h : 3 ≤ m + 1 + 1} {h' : 0 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 3 h).toFun ((S.s (m + 1) 0 h').toFun x) =
      (S.s m 0 (Nat.zero_le m)).toFun ((S.d m 2 (by omega)).toFun x) :=
  S.d_s_gt m 3 0 h h' (by omega) x

theorem d0s1 {m : Nat} {h : 0 ≤ m + 1 + 1} {h' : 1 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 0 h).toFun ((S.s (m + 1) 1 h').toFun x) =
      (S.s m 0 (Nat.zero_le m)).toFun ((S.d m 0 (Nat.zero_le _)).toFun x) :=
  S.d_s_lt m 0 1 (Nat.zero_le _) h' (by omega) x

theorem d1s1 {m : Nat} {h : 1 ≤ m + 1 + 1} {h' : 1 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 1 h).toFun ((S.s (m + 1) 1 h').toFun x) = x := S.d_s_eq (m + 1) 1 h' x

theorem d2s1 {m : Nat} {h : 2 ≤ m + 1 + 1} {h' : 1 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 2 h).toFun ((S.s (m + 1) 1 h').toFun x) = x := S.d_s_succ (m + 1) 1 h' x

theorem d3s1 {m : Nat} {h : 3 ≤ m + 1 + 1} {h' : 1 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 3 h).toFun ((S.s (m + 1) 1 h').toFun x) =
      (S.s m 1 (by omega)).toFun ((S.d m 2 (by omega)).toFun x) :=
  S.d_s_gt m 3 1 h h' (by omega) x

theorem dis1 {m i : Nat} {h : i ≤ m + 1 + 1} {h' : 1 ≤ m + 1} (h3 : 3 ≤ i) (x : S.G (m + 1)) :
    (S.d (m + 1) i h).toFun ((S.s (m + 1) 1 h').toFun x) =
      (S.s m 1 (by omega)).toFun ((S.d m (i - 1) (by omega)).toFun x) :=
  S.d_s_gt m i 1 h h' (by omega) x

theorem d0s2 {m : Nat} {h : 0 ≤ m + 1 + 1} {h' : 2 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 0 h).toFun ((S.s (m + 1) 2 h').toFun x) =
      (S.s m 1 (by omega)).toFun ((S.d m 0 (Nat.zero_le _)).toFun x) :=
  S.d_s_lt m 0 2 (Nat.zero_le _) h' (by omega) x

theorem d1s2 {m : Nat} {h : 1 ≤ m + 1 + 1} {h' : 2 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 1 h).toFun ((S.s (m + 1) 2 h').toFun x) =
      (S.s m 1 (by omega)).toFun ((S.d m 1 (by omega)).toFun x) :=
  S.d_s_lt m 1 2 (by omega) h' (by omega) x

theorem d2s2 {m : Nat} {h : 2 ≤ m + 1 + 1} {h' : 2 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 2 h).toFun ((S.s (m + 1) 2 h').toFun x) = x := S.d_s_eq (m + 1) 2 h' x

theorem d3s2 {m : Nat} {h : 3 ≤ m + 1 + 1} {h' : 2 ≤ m + 1} (x : S.G (m + 1)) :
    (S.d (m + 1) 3 h).toFun ((S.s (m + 1) 2 h').toFun x) = x := S.d_s_succ (m + 1) 2 h' x

theorem dis2 {m i : Nat} {h : i ≤ m + 1 + 1} {h' : 2 ≤ m + 1} (h4 : 4 ≤ i) (x : S.G (m + 1)) :
    (S.d (m + 1) i h).toFun ((S.s (m + 1) 2 h').toFun x) =
      (S.s m 2 (by omega)).toFun ((S.d m (i - 1) (by omega)).toFun x) :=
  S.d_s_gt m i 2 h h' (by omega) x

theorem ddi0 {n i : Nat} {h : i ≤ n + 1} {h' : 0 ≤ n + 1 + 1} (x : S.G (n + 1 + 1)) :
    (S.d n i h).toFun ((S.d (n + 1) 0 h').toFun x) =
      (S.d n 0 (Nat.zero_le _)).toFun ((S.d (n + 1) (i + 1) (by omega)).toFun x) :=
  (S.d_d n 0 (i + 1) (Nat.zero_le _) (by omega) (by omega) x).symm

/-! Moore subgroups, cycles and boundaries -/

theorem mm_elim {n : Nat} {x : S.G (n + 1)} (hx : mooreMem S (n + 1) x) (i : Nat)
    (h1 : 1 ≤ i) (h2 : i ≤ n + 1) : (S.d n i h2).toFun x = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact hx j (by omega)

theorem mm_intro {n : Nat} {x : S.G (n + 1)}
    (h : ∀ (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ n + 1), (S.d n i h2).toFun x = 1) :
    mooreMem S (n + 1) x :=
  fun i _ => h (i + 1) (by omega) (by omega)

theorem mc_succ {k : Nat} {x : S.G (k + 1)} :
    mooreCycleMem S (k + 1) x ↔
      mooreMem S (k + 1) x ∧ (S.d k 0 (Nat.zero_le (k + 1))).toFun x = 1 := Iff.rfl

theorem mm_one (n : Nat) : mooreMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k => exact mm_intro (fun i _ h2 => gh_one _)

theorem mm_mul {n : Nat} {x y : S.G n} (hx : mooreMem S n x) (hy : mooreMem S n y) :
    mooreMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k =>
    exact mm_intro (fun i h1 h2 => by
      rw [gh_mul, mm_elim hx i h1 h2, mm_elim hy i h1 h2, one_mul])

theorem mm_inv {n : Nat} {x : S.G n} (hx : mooreMem S n x) : mooreMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k =>
    exact mm_intro (fun i h1 h2 => by rw [gh_inv, mm_elim hx i h1 h2, inv_one])

theorem mc_mm {n : Nat} {x : S.G n} (hx : mooreCycleMem S n x) : mooreMem S n x := by
  cases n with
  | zero => trivial
  | succ k => exact (mc_succ.mp hx).1

theorem mc_one (n : Nat) : mooreCycleMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k => exact mc_succ.mpr ⟨mm_one _, gh_one _⟩

theorem mc_mul {n : Nat} {x y : S.G n} (hx : mooreCycleMem S n x) (hy : mooreCycleMem S n y) :
    mooreCycleMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k =>
    obtain ⟨hx1, hx2⟩ := mc_succ.mp hx
    obtain ⟨hy1, hy2⟩ := mc_succ.mp hy
    exact mc_succ.mpr ⟨mm_mul hx1 hy1, by rw [gh_mul, hx2, hy2, one_mul]⟩

theorem mc_inv {n : Nat} {x : S.G n} (hx : mooreCycleMem S n x) : mooreCycleMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k =>
    obtain ⟨hx1, hx2⟩ := mc_succ.mp hx
    exact mc_succ.mpr ⟨mm_inv hx1, by rw [gh_inv, hx2, inv_one]⟩

theorem mb_one (n : Nat) : mooreBoundaryMem S n 1 := ⟨1, mm_one _, gh_one _⟩

theorem mb_mul {n : Nat} {x y : S.G n} (hx : mooreBoundaryMem S n x)
    (hy : mooreBoundaryMem S n y) : mooreBoundaryMem S n (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, mm_mul ha hb, gh_mul _ a b⟩

theorem mb_inv {n : Nat} {x : S.G n} (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem S n x⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a⁻¹, mm_inv ha, gh_inv _ a⟩

theorem mm_d0 {n : Nat} {y : S.G (n + 1 + 1)} (hy : mooreMem S (n + 1 + 1) y) :
    mooreMem S (n + 1) ((S.d (n + 1) 0 (Nat.zero_le _)).toFun y) :=
  mm_intro (fun i _ _ => by rw [ddi0, mm_elim hy (i + 1) (by omega) (by omega), gh_one])

theorem mm_d0' {n : Nat} {y : S.G (n + 1)} (hy : mooreMem S (n + 1) y) :
    mooreMem S n ((S.d n 0 (Nat.zero_le _)).toFun y) := by
  cases n with
  | zero => trivial
  | succ m => exact mm_d0 hy

theorem d0d0 {n : Nat} {y : S.G (n + 1 + 1)} (hy : mooreMem S (n + 1 + 1) y) :
    (S.d n 0 (Nat.zero_le _)).toFun ((S.d (n + 1) 0 (Nat.zero_le _)).toFun y) = 1 := by
  rw [ddi0, mm_elim hy (0 + 1) (by omega) (by omega), gh_one]

theorem mb_mc {n : Nat} {x : S.G n} (hx : mooreBoundaryMem S n x) : mooreCycleMem S n x := by
  obtain ⟨y, hy, rfl⟩ := hx
  cases n with
  | zero => trivial
  | succ m => exact mc_succ.mpr ⟨mm_d0 hy, d0d0 hy⟩

theorem mb_conj {n : Nat} {z x : S.G n} (hz : mooreMem S n z) (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem S n (z * x * z⁻¹) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(S.s n 0 (Nat.zero_le n)).toFun z * y * ((S.s n 0 (Nat.zero_le n)).toFun z)⁻¹,
    mm_intro (fun i h1 h2 => ?_), ?_⟩
  · rw [gh_mul, gh_mul, gh_inv]
    rcases Nat.lt_or_ge i 2 with hlt | hge
    · obtain rfl : i = 1 := by omega
      rw [d1s0, mm_elim hy 1 le_rfl h2]
      group
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [dis0 hge, mm_elim hz (i - 1) (by omega) (by omega), gh_one, mm_elim hy i h1 h2]
      group
  · rw [gh_mul, gh_mul, gh_inv, d0s0]

theorem mb_comm {m : Nat} {x y : S.G (m + 1)} (hx : mooreCycleMem S (m + 1) x)
    (hy : mooreCycleMem S (m + 1) y) :
    mooreBoundaryMem S (m + 1) (x * y * x⁻¹ * y⁻¹) := by
  obtain ⟨hxm, _⟩ := mc_succ.mp hx
  obtain ⟨hym, hy0⟩ := mc_succ.mp hy
  refine ⟨(S.s (m + 1) 0 (Nat.zero_le _)).toFun x * (S.s (m + 1) 0 (Nat.zero_le _)).toFun y *
      ((S.s (m + 1) 0 (Nat.zero_le _)).toFun x)⁻¹ * ((S.s (m + 1) 0 (Nat.zero_le _)).toFun y)⁻¹ *
      ((S.s (m + 1) 0 (Nat.zero_le _)).toFun x * (S.s (m + 1) 1 (by omega)).toFun y *
      ((S.s (m + 1) 0 (Nat.zero_le _)).toFun x)⁻¹ * ((S.s (m + 1) 1 (by omega)).toFun y)⁻¹)⁻¹,
    mm_intro (fun i h1 h2 => ?_), ?_⟩
  · simp only [gh_mul, gh_inv]
    rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | h3
    · simp only [d1s0, d1s1]
      group
    · simp only [d2s0, d2s1, mm_elim hxm 1 le_rfl (by omega), mm_elim hym 1 le_rfl (by omega),
        gh_one]
      group
    · simp only [dis0 (by omega : 2 ≤ i), dis1 h3, mm_elim hxm (i - 1) (by omega) (by omega),
        mm_elim hym (i - 1) (by omega) (by omega), gh_one]
      group
  · simp only [gh_mul, gh_inv, d0s0, d0s1, hy0, gh_one]
    group

/-! Groups `π_n(S)` -/

def mooreSub (S : SimplicialGroup) (n : Nat) : SubgroupP (S.G n) :=
  ⟨mooreMem S n, mm_one n, fun hx hy => mm_mul hx hy, fun hx => mm_inv hx⟩

def mooreGrp (S : SimplicialGroup) (n : Nat) : Group {a : S.G n // mooreMem S n a} :=
  subgroupGroup (mooreSub S n)

def cycSub (S : SimplicialGroup) (n : Nat) : SubgroupP (S.G n) :=
  ⟨mooreCycleMem S n, mc_one n, fun hx hy => mc_mul hx hy, fun hx => mc_inv hx⟩

def cycGrp (S : SimplicialGroup) (n : Nat) : Group {a : S.G n // mooreCycleMem S n a} :=
  subgroupGroup (cycSub S n)

def bndN (S : SimplicialGroup) (n : Nat) :
    @NSub {a : S.G n // mooreCycleMem S n a} (cycGrp S n) :=
  @NSub.mk _ (cycGrp S n) (fun a => mooreBoundaryMem S n a.1) (mb_one n)
    (fun hx hy => mb_mul hx hy) (fun hx => mb_inv hx) (fun z _ hx => mb_conj (mc_mm z.2) hx)

def piGrp (S : SimplicialGroup) (n : Nat) : Group («PiType» S n) :=
  qGroup (bndN S n) (piRel S n) (fun _ _ => Iff.rfl)

theorem pi_comm (S : SimplicialGroup) (m : Nat) (u v : «PiType» S (m + 1)) :
    (piGrp S (m + 1)).mul u v = (piGrp S (m + 1)).mul v u := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep u
  obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep v
  have key : Quot.mk (piRel S (m + 1)) (⟨x * y, mc_mul hx hy⟩ : {a // mooreCycleMem S (m + 1) a}) =
      Quot.mk (piRel S (m + 1)) ⟨y * x, mc_mul hy hx⟩ := by
    apply (qeq (bndN S (m + 1)) (piRel S (m + 1)) (fun _ _ => Iff.rfl)).mpr
    show mooreBoundaryMem S (m + 1) ((x * y)⁻¹ * (y * x))
    rw [show (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y⁻¹⁻¹ * x⁻¹⁻¹ by group]
    exact mb_comm (mc_inv hy) (mc_inv hx)
  exact key

theorem part1 : ∀ (S : SimplicialGroup),
      (∀ (n : Nat) (z x : S.G n),
        mooreMem S n z → mooreBoundaryMem S n x → mooreBoundaryMem S n (z * x * z⁻¹)) ∧
      (∀ (n : Nat),
        ∃ (grpZ : Group {a : S.G n // mooreCycleMem S n a})
          (grpPi : Group («PiType» S n)),
          (∀ x y : {a : S.G n // mooreCycleMem S n a}, (grpZ.mul x y).1 = x.1 * y.1) ∧
          @IsInducedGroupOp _ _ grpZ (piMk S n) grpPi ∧
          (n ≥ 1 → ∀ u v : «PiType» S n, grpPi.mul u v = grpPi.mul v u)) := by
  intro S
  refine ⟨fun n z x hz hx => mb_conj hz hx, fun n => ⟨cycGrp S n, piGrp S n,
    fun x y => rfl, ⟨rfl, fun x y => rfl⟩, ?_⟩⟩
  intro hn u v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact pi_comm S m u v

end SG

/-! Peiffer identities -/

section P2

variable {S : SimplicialGroup}

theorem mm_conjG {n : Nat} (g : S.G n) {x : S.G n} (hx : mooreMem S n x) :
    mooreMem S n (g * x * g⁻¹) := by
  cases n with
  | zero => trivial
  | succ k =>
    exact mm_intro (fun i h1 h2 => by
      rw [gh_mul, gh_mul, gh_inv, mm_elim hx i h1 h2]
      group)

theorem peiffer {n : Nat} {z h : S.G (n + 1)} (hz : mooreMem S (n + 1) z)
    (hh : mooreMem S (n + 1) h) (c : S.G (n + 1))
    (hc : c = (S.s n 0 (Nat.zero_le n)).toFun ((S.d n 0 (Nat.zero_le _)).toFun z)) :
    mooreBoundaryMem S (n + 1) (z * h * z⁻¹ * (c * h * c⁻¹)⁻¹) := by
  subst hc
  refine ⟨(S.s (n + 1) 0 (Nat.zero_le _)).toFun z * (S.s (n + 1) 0 (Nat.zero_le _)).toFun h *
      ((S.s (n + 1) 0 (Nat.zero_le _)).toFun z)⁻¹ * ((S.s (n + 1) 0 (Nat.zero_le _)).toFun h)⁻¹ *
      ((S.s (n + 1) 1 (by omega)).toFun z * (S.s (n + 1) 0 (Nat.zero_le _)).toFun h *
      ((S.s (n + 1) 1 (by omega)).toFun z)⁻¹ * ((S.s (n + 1) 0 (Nat.zero_le _)).toFun h)⁻¹)⁻¹,
    mm_intro (fun i h1 h2 => ?_), ?_⟩
  · simp only [gh_mul, gh_inv]
    rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | h3
    · simp only [d1s0, d1s1]
      group
    · simp only [d2s0, d2s1, mm_elim hz 1 le_rfl (by omega), mm_elim hh 1 le_rfl (by omega),
        gh_one]
      group
    · simp only [dis0 (by omega : 2 ≤ i), dis1 h3, mm_elim hz (i - 1) (by omega) (by omega),
        mm_elim hh (i - 1) (by omega) (by omega), gh_one]
      group
  · simp only [gh_mul, gh_inv, d0s0, d0s1]
    group

theorem c0_faces {m : Nat} {x : S.G (m + 1 + 1)} (hx : mooreMem S (m + 1 + 1) x) (j : Nat)
    (hj : j ≤ m + 1) : (S.d m j hj).toFun ((S.d (m + 1) 0 (Nat.zero_le _)).toFun x) = 1 := by
  rw [ddi0, mm_elim hx (j + 1) (by omega) (by omega), gh_one]

theorem relW {m : Nat} {c0 : S.G (m + 1)}
    (hc0 : ∀ (j : Nat) (hj : j ≤ m + 1), (S.d m j hj).toFun c0 = 1)
    {y : S.G (m + 1 + 1)} (hy : mooreMem S (m + 1 + 1) y) (c : S.G (m + 1 + 1))
    (hc : c = (S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) (e : S.G (m + 1))
    (he : e = (S.d (m + 1) 0 (Nat.zero_le _)).toFun y) :
    mooreBoundaryMem S (m + 1 + 1)
      (c * y * c⁻¹ * y⁻¹ * ((c * (S.s (m + 1) 0 (Nat.zero_le _)).toFun e * c⁻¹ *
        ((S.s (m + 1) 0 (Nat.zero_le _)).toFun e)⁻¹)⁻¹ *
        (c * (S.s (m + 1) 1 (by omega)).toFun e * c⁻¹ *
        ((S.s (m + 1) 1 (by omega)).toFun e)⁻¹))) := by
  subst hc he
  refine ⟨(S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) *
      (S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun y *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0))⁻¹ *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun y)⁻¹ *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) *
      (S.s (m + 1 + 1) 1 (by omega)).toFun y *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0))⁻¹ *
      ((S.s (m + 1 + 1) 1 (by omega)).toFun y)⁻¹)⁻¹ *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) *
      (S.s (m + 1 + 1) 2 (by omega)).toFun y *
      ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0))⁻¹ *
      ((S.s (m + 1 + 1) 2 (by omega)).toFun y)⁻¹),
    mm_intro (fun i h1 h2 => ?_), ?_⟩
  · simp only [gh_mul, gh_inv]
    rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | h3
    · simp only [d1s0, d1s1, d1s2, mm_elim hy 1 le_rfl (by omega), gh_one]
      group
    · simp only [d2s0, d1s0, d2s1, d2s2, mm_elim hy 1 le_rfl (by omega), gh_one]
      group
    · have hσ : (S.d (m + 1 + 1) i h2).toFun ((S.s (m + 1 + 1) 0 (Nat.zero_le _)).toFun
          ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0)) = 1 := by
        rw [dis0 (by omega : 2 ≤ i), dis0 (by omega : 2 ≤ i - 1), hc0, gh_one, gh_one]
      rw [hσ]
      group
  · simp only [gh_mul, gh_inv, d0s0, d0s1, d0s2]
    group

theorem relW_h {m : Nat} {c0 : S.G (m + 1)}
    (hc0 : ∀ (j : Nat) (hj : j ≤ m + 1), (S.d m j hj).toFun c0 = 1) (e : S.G (m + 1)) :
    mooreMem S (m + 1 + 1)
      ((((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) * (S.s (m + 1) 0 (Nat.zero_le _)).toFun e *
        ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0)⁻¹ *
        ((S.s (m + 1) 0 (Nat.zero_le _)).toFun e)⁻¹)⁻¹ *
        (((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) * (S.s (m + 1) 1 (by omega)).toFun e *
        ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0)⁻¹ *
        ((S.s (m + 1) 1 (by omega)).toFun e)⁻¹)) := by
  refine mm_intro (fun i h1 h2 => ?_)
  simp only [gh_mul, gh_inv]
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h3
  · simp only [d1s0, d1s1]
    group
  · have hc : (S.d (m + 1) i h2).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun c0) = 1 := by
      rw [dis0 h3, hc0, gh_one]
    rw [hc]
    group

/-! Relative cycles and boundaries -/

variable {H : SimplicialSubgroup S}

theorem hcomm {n : Nat} {a b : S.G n} (ha : (H.sub n).mem a) (hb : (H.sub n).mem b) :
    (H.sub n).mem (a * b * a⁻¹ * b⁻¹) :=
  (H.sub n).mul_mem ((H.sub n).mul_mem ((H.sub n).mul_mem ha hb) ((H.sub n).inv_mem ha))
    ((H.sub n).inv_mem hb)

theorem rc_one (n : Nat) : relCycleMem S H n 1 :=
  ⟨mm_one _, by rw [gh_one]; exact (H.sub n).one_mem⟩

theorem rc_mul {n : Nat} {x y : S.G (n + 1)} (hx : relCycleMem S H n x)
    (hy : relCycleMem S H n y) : relCycleMem S H n (x * y) :=
  ⟨mm_mul hx.1 hy.1, by rw [gh_mul]; exact (H.sub n).mul_mem hx.2 hy.2⟩

theorem rc_inv {n : Nat} {x : S.G (n + 1)} (hx : relCycleMem S H n x) :
    relCycleMem S H n x⁻¹ :=
  ⟨mm_inv hx.1, by rw [gh_inv]; exact (H.sub n).inv_mem hx.2⟩

theorem rb_one (n : Nat) : relBoundaryMem S H n 1 :=
  ⟨1, 1, mb_one _, mm_one _, (H.sub _).one_mem, (one_mul 1).symm⟩

theorem rb_mul {n : Nat} {x y : S.G (n + 1)} (hx : relBoundaryMem S H n x)
    (hy : relBoundaryMem S H n y) : relBoundaryMem S H n (x * y) := by
  obtain ⟨b, h, hb, hh, hH, rfl⟩ := hx
  obtain ⟨b', h', hb', hh', hH', rfl⟩ := hy
  exact ⟨b * (h * b' * h⁻¹), h * h', mb_mul hb (mb_conj hh hb'), mm_mul hh hh',
    (H.sub _).mul_mem hH hH', by group⟩

theorem rb_inv {n : Nat} {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) :
    relBoundaryMem S H n x⁻¹ := by
  obtain ⟨b, h, hb, hh, hH, rfl⟩ := hx
  exact ⟨h⁻¹ * b⁻¹ * h⁻¹⁻¹, h⁻¹, mb_conj (mm_inv hh) (mb_inv hb), mm_inv hh,
    (H.sub _).inv_mem hH, by group⟩

theorem rb_conj {n : Nat} {z x : S.G (n + 1)} (hz : relCycleMem S H n z)
    (hx : relBoundaryMem S H n x) : relBoundaryMem S H n (z * x * z⁻¹) := by
  obtain ⟨b, h, hb, hh, hH, rfl⟩ := hx
  obtain ⟨c, hc⟩ : ∃ c, c = (S.s n 0 (Nat.zero_le n)).toFun ((S.d n 0 (Nat.zero_le _)).toFun z) :=
    ⟨_, rfl⟩
  have hcH : (H.sub (n + 1)).mem c := by
    rw [hc]
    exact H.s_closed n 0 _ _ hz.2
  refine ⟨z * b * z⁻¹ * (z * h * z⁻¹ * (c * h * c⁻¹)⁻¹), c * h * c⁻¹,
    mb_mul (mb_conj hz.1 hb) (peiffer hz.1 hh c hc), mm_conjG c hh,
    (H.sub _).mul_mem ((H.sub _).mul_mem hcH hH) ((H.sub _).inv_mem hcH), by group⟩

theorem rel_comm {m : Nat} {x y : S.G (m + 1 + 1)} (hx : relCycleMem S H (m + 1) x)
    (hy : relCycleMem S H (m + 1) y) : relBoundaryMem S H (m + 1) (x * y * x⁻¹ * y⁻¹) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (S.s (m + 1) 0 (Nat.zero_le _)).toFun
      ((S.d (m + 1) 0 (Nat.zero_le _)).toFun x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (S.d (m + 1) 0 (Nat.zero_le _)).toFun y := ⟨_, rfl⟩
  have hP := peiffer hx.1 hy.1 c hc
  have hW := relW (c0_faces hx.1) hy.1 c hc e he
  have hN := relW_h (c0_faces hx.1) e
  rw [← hc] at hN
  have hcH : (H.sub (m + 1 + 1)).mem c := by
    rw [hc]
    exact H.s_closed _ 0 _ _ hx.2
  have heH : (H.sub (m + 1)).mem e := by
    rw [he]
    exact hy.2
  have hhH := (H.sub _).mul_mem ((H.sub _).inv_mem (hcomm hcH (H.s_closed _ 0 (Nat.zero_le _) _ heH)))
    (hcomm hcH (H.s_closed _ 1 (by omega) _ heH))
  exact ⟨_, _, mb_mul hP hW, mm_inv hN, (H.sub _).inv_mem hhH, by group⟩

/-! The subgroup simplicial group -/

theorem sub_mm {n : Nat} {a : (subSimplicialGroup S H).G n} :
    mooreMem (subSimplicialGroup S H) n a ↔ mooreMem S n a.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k =>
    exact ⟨fun h i hi => congrArg Subtype.val (h i hi), fun h i hi => Subtype.ext (h i hi)⟩

theorem sub_mc {n : Nat} {a : (subSimplicialGroup S H).G n} :
    mooreCycleMem (subSimplicialGroup S H) n a ↔ mooreCycleMem S n a.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k =>
    rw [mc_succ, mc_succ]
    exact ⟨fun h => ⟨sub_mm.mp h.1, congrArg Subtype.val h.2⟩,
      fun h => ⟨sub_mm.mpr h.1, Subtype.ext h.2⟩⟩

theorem sub_mb {n : Nat} {a : (subSimplicialGroup S H).G n} :
    mooreBoundaryMem (subSimplicialGroup S H) n a ↔
      ∃ y : S.G (n + 1), (H.sub (n + 1)).mem y ∧ mooreMem S (n + 1) y ∧
        (S.d n 0 (Nat.zero_le _)).toFun y = a.1 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y.1, y.2, sub_mm.mp hy, congrArg Subtype.val he⟩
  · rintro ⟨y, hH, hy, he⟩
    exact ⟨⟨y, hH⟩, sub_mm.mpr hy, Subtype.ext he⟩

theorem mc_rc {n : Nat} {a : S.G (n + 1)} (h : mooreCycleMem S (n + 1) a) :
    relCycleMem S H n a :=
  ⟨(mc_succ.mp h).1, by rw [(mc_succ.mp h).2]; exact (H.sub n).one_mem⟩

theorem mb_rb {n : Nat} {a : S.G (n + 1)} (h : mooreBoundaryMem S (n + 1) a) :
    relBoundaryMem S H n a :=
  ⟨a, 1, h, mm_one _, (H.sub _).one_mem, (mul_one a).symm⟩

end P2

def relSub (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) : SubgroupP (S.G (n + 1)) :=
  ⟨relCycleMem S H n, rc_one n, fun hx hy => rc_mul hx hy, fun hx => rc_inv hx⟩

def relGrp (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    Group {a : S.G (n + 1) // relCycleMem S H n a} :=
  subgroupGroup (relSub S H n)

def relN (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @NSub {a : S.G (n + 1) // relCycleMem S H n a} (relGrp S H n) :=
  @NSub.mk _ (relGrp S H n) (fun a => relBoundaryMem S H n a.1) (rb_one n)
    (fun hx hy => rb_mul hx hy) (fun hx => rb_inv hx) (fun z _ hx => rb_conj z.2 hx)

def piRelGrp (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    Group (PiRelType S H n) :=
  qGroup (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)

theorem pirel_comm (S : SimplicialGroup) (H : SimplicialSubgroup S) (m : Nat)
    (u v : PiRelType S H (m + 1)) :
    (piRelGrp S H (m + 1)).mul u v = (piRelGrp S H (m + 1)).mul v u := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep u
  obtain ⟨⟨y, hy⟩, rfl⟩ := Quot.exists_rep v
  have key : Quot.mk (piRelPairRel S H (m + 1))
      (⟨x * y, rc_mul hx hy⟩ : {a // relCycleMem S H (m + 1) a}) =
      Quot.mk (piRelPairRel S H (m + 1)) ⟨y * x, rc_mul hy hx⟩ := by
    apply (qeq (relN S H (m + 1)) (piRelPairRel S H (m + 1)) (fun _ _ => Iff.rfl)).mpr
    show relBoundaryMem S H (m + 1) ((x * y)⁻¹ * (y * x))
    rw [show (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y⁻¹⁻¹ * x⁻¹⁻¹ by group]
    exact rel_comm (rc_inv hy) (rc_inv hx)
  exact key

def iMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom («PiType» (subSimplicialGroup S H) n) («PiType» S n)
      (piGrp (subSimplicialGroup S H) n) (piGrp S n) :=
  qhom (bndN (subSimplicialGroup S H) n) (piRel (subSimplicialGroup S H) n) (fun _ _ => Iff.rfl)
    (bndN S n) (piRel S n) (fun _ _ => Iff.rfl) (fun x => ⟨x.1.1, sub_mc.mp x.2⟩)
    (fun _ _ => rfl) (fun x hx => by
      obtain ⟨y, _, hy, he⟩ := sub_mb.mp hx
      exact ⟨y, hy, he⟩)

def jMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom («PiType» S (n + 1)) (PiRelType S H n) (piGrp S (n + 1)) (piRelGrp S H n) :=
  qhom (bndN S (n + 1)) (piRel S (n + 1)) (fun _ _ => Iff.rfl)
    (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl) (fun x => ⟨x.1, mc_rc x.2⟩)
    (fun _ _ => rfl) (fun _ hx => mb_rb hx)

def dMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (PiRelType S H n) («PiType» (subSimplicialGroup S H) n)
      (piRelGrp S H n) (piGrp (subSimplicialGroup S H) n) :=
  qhom (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)
    (bndN (subSimplicialGroup S H) n) (piRel (subSimplicialGroup S H) n) (fun _ _ => Iff.rfl)
    (fun x => ⟨⟨(S.d n 0 (Nat.zero_le _)).toFun x.1, x.2.2⟩,
      sub_mc.mpr (mb_mc ⟨x.1, x.2.1, rfl⟩)⟩)
    (fun x y => Subtype.ext (Subtype.ext (gh_mul _ x.1 y.1)))
    (fun x hx => by
      obtain ⟨b, h, hb, hh, hH, he⟩ := hx
      refine sub_mb.mpr ⟨h, hH, hh, ?_⟩
      show (S.d n 0 (Nat.zero_le _)).toFun h = (S.d n 0 (Nat.zero_le _)).toFun x.1
      rw [he, gh_mul, (mc_succ.mp (mb_mc hb)).2, one_mul])

theorem iMap_mk (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (a : {a : (subSimplicialGroup S H).G n // mooreCycleMem (subSimplicialGroup S H) n a}) :
    @GroupHom.toFun _ _ (piGrp (subSimplicialGroup S H) n) (piGrp S n) (iMap S H n) (Quot.mk _ a) = Quot.mk (piRel S n) ⟨a.1.1, sub_mc.mp a.2⟩ := rfl

theorem jMap_mk (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (a : {a : S.G (n + 1) // mooreCycleMem S (n + 1) a}) :
    @GroupHom.toFun _ _ (piGrp S (n + 1)) (piRelGrp S H n) (jMap S H n) (Quot.mk _ a) = Quot.mk (piRelPairRel S H n) ⟨a.1, mc_rc a.2⟩ := rfl

theorem dMap_mk (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (a : {a : S.G (n + 1) // relCycleMem S H n a}) :
    @GroupHom.toFun _ _ (piRelGrp S H n) (piGrp (subSimplicialGroup S H) n) (dMap S H n) (Quot.mk _ a) = Quot.mk (piRel (subSimplicialGroup S H) n)
      ⟨⟨(S.d n 0 (Nat.zero_le _)).toFun a.1, a.2.2⟩, sub_mc.mpr (mb_mc ⟨a.1, a.2.1, rfl⟩)⟩ := rfl

theorem ex1 (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : «PiType» S (n + 1)) :
    (∃ y, @GroupHom.toFun _ _ (piGrp (subSimplicialGroup S H) (n + 1)) (piGrp S (n + 1)) (iMap S H (n + 1)) y = x) ↔ @GroupHom.toFun _ _ (piGrp S (n + 1)) (piRelGrp S H n) (jMap S H n) x = (piRelGrp S H n).one := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    rw [← hy, iMap_mk, jMap_mk]
    apply (qone_iff' (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)).mpr
    exact ⟨1, b.1.1, mb_one _, mc_mm (sub_mc.mp b.2), b.1.2, (one_mul _).symm⟩
  · intro h
    rw [jMap_mk] at h
    obtain ⟨b, k, hb, hk, hkH, he⟩ :=
      (qone_iff' (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)).mp h
    have hkc : mooreCycleMem S (n + 1) k := by
      have h2 := mc_mul (mc_inv (mb_mc hb)) a.2
      rwa [show a.1 = b * k from he, inv_mul_cancel_left] at h2
    refine ⟨Quot.mk _ ⟨⟨k, hkH⟩, sub_mc.mpr hkc⟩, ?_⟩
    rw [iMap_mk]
    apply (qeq (bndN S (n + 1)) (piRel S (n + 1)) (fun _ _ => Iff.rfl)).mpr
    show mooreBoundaryMem S (n + 1) (k⁻¹ * a.1)
    rw [show a.1 = b * k from he, show k⁻¹ * (b * k) = k⁻¹ * b * k⁻¹⁻¹ by group]
    exact mb_conj (mm_inv hk) hb

theorem ex2 (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : PiRelType S H n) :
    (∃ y, @GroupHom.toFun _ _ (piGrp S (n + 1)) (piRelGrp S H n) (jMap S H n) y = x) ↔
      @GroupHom.toFun _ _ (piRelGrp S H n) (piGrp (subSimplicialGroup S H) n) (dMap S H n) x = (piGrp (subSimplicialGroup S H) n).one := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    rw [← hy, jMap_mk, dMap_mk]
    apply (qone_iff' (bndN (subSimplicialGroup S H) n) (piRel (subSimplicialGroup S H) n)
      (fun _ _ => Iff.rfl)).mpr
    refine sub_mb.mpr ⟨1, (H.sub _).one_mem, mm_one _, ?_⟩
    show (S.d n 0 (Nat.zero_le _)).toFun 1 = (S.d n 0 (Nat.zero_le _)).toFun b.1
    rw [gh_one, (mc_succ.mp b.2).2]
  · intro h
    rw [dMap_mk] at h
    obtain ⟨y, hyH, hy, hye⟩ := sub_mb.mp
      ((qone_iff' (bndN (subSimplicialGroup S H) n) (piRel (subSimplicialGroup S H) n)
        (fun _ _ => Iff.rfl)).mp h)
    have hye' : (S.d n 0 (Nat.zero_le _)).toFun y = (S.d n 0 (Nat.zero_le _)).toFun a.1 := hye
    have hc : mooreCycleMem S (n + 1) (a.1 * y⁻¹) :=
      mc_succ.mpr ⟨mm_mul a.2.1 (mm_inv hy), by rw [gh_mul, gh_inv, hye', mul_inv_cancel]⟩
    refine ⟨Quot.mk _ ⟨a.1 * y⁻¹, hc⟩, ?_⟩
    rw [jMap_mk]
    apply (qeq (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)).mpr
    show relBoundaryMem S H n ((a.1 * y⁻¹)⁻¹ * a.1)
    exact ⟨1, y, mb_one _, hy, hyH, by group⟩

theorem ex3 (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : «PiType» (subSimplicialGroup S H) n) :
    (∃ y, @GroupHom.toFun _ _ (piRelGrp S H n) (piGrp (subSimplicialGroup S H) n) (dMap S H n) y = x) ↔ @GroupHom.toFun _ _ (piGrp (subSimplicialGroup S H) n) (piGrp S n) (iMap S H n) x = (piGrp S n).one := by
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    rw [← hy, dMap_mk, iMap_mk]
    apply (qone_iff' (bndN S n) (piRel S n) (fun _ _ => Iff.rfl)).mpr
    exact ⟨a.1, a.2.1, rfl⟩
  · intro h
    rw [iMap_mk] at h
    obtain ⟨y, hy, hye⟩ := (qone_iff' (bndN S n) (piRel S n) (fun _ _ => Iff.rfl)).mp h
    have hye' : (S.d n 0 (Nat.zero_le _)).toFun y = b.1.1 := hye
    refine ⟨Quot.mk _ ⟨y, hy, by rw [hye']; exact b.1.2⟩, ?_⟩
    rw [dMap_mk]
    exact congrArg _ (Subtype.ext (Subtype.ext hye'))

theorem part2 : ∀ (S : SimplicialGroup) (H : SimplicialSubgroup S),
      ∃ (grpPiS : ∀ n, Group («PiType» S n))
        (grpPiH : ∀ n, Group («PiType» (subSimplicialGroup S H) n))
        (grpPiRel : ∀ n, Group (PiRelType S H n))
        (iMap : ∀ n, @GroupHom («PiType» (subSimplicialGroup S H) n) («PiType» S n) (grpPiH n) (grpPiS n))
        (jMap : ∀ n, @GroupHom («PiType» S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
        (dMap : ∀ n, @GroupHom (PiRelType S H n) («PiType» (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n)),
        (∀ (n : Nat) (z x : S.G (n + 1)),
          relCycleMem S H n z → relBoundaryMem S H n x → relBoundaryMem S H n (z * x * z⁻¹)) ∧
        (∀ (n : Nat) (x y : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hxy : relCycleMem S H n (x.1 * y.1),
            (grpPiRel n).mul (piRelMk S H n x) (piRelMk S H n y) = piRelMk S H n ⟨x.1 * y.1, hxy⟩) ∧
        (∀ (n : Nat) (x : {a : (subSimplicialGroup S H).G n // mooreCycleMem (subSimplicialGroup S H) n a}),
          ∃ hx : mooreCycleMem S n x.1.1,
            (iMap n).toFun (piMk (subSimplicialGroup S H) n x) = piMk S n ⟨x.1.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // mooreCycleMem S (n + 1) a}),
          ∃ hx : relCycleMem S H n x.1,
            (jMap n).toFun (piMk S (n + 1) x) = piRelMk S H n ⟨x.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hx : mooreCycleMem (subSimplicialGroup S H) n ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩,
            (dMap n).toFun (piRelMk S H n x) =
              piMk (subSimplicialGroup S H) n ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, hx⟩) ∧
        (∀ (n : Nat), n ≥ 1 → ∀ u v : PiRelType S H n,
          (grpPiRel n).mul u v = (grpPiRel n).mul v u) ∧
        (∀ (n : Nat) (x : «PiType» S (n + 1)),
          (∃ y, (iMap (n + 1)).toFun y = x) ↔ (jMap n).toFun x = (grpPiRel n).one) ∧
        (∀ (n : Nat) (x : PiRelType S H n),
          (∃ y, (jMap n).toFun y = x) ↔ (dMap n).toFun x = (grpPiH n).one) ∧
        (∀ (n : Nat) (x : «PiType» (subSimplicialGroup S H) n),
          (∃ y, (dMap n).toFun y = x) ↔ (iMap n).toFun x = (grpPiS n).one) := by
  intro S H
  refine ⟨piGrp S, piGrp (subSimplicialGroup S H), piRelGrp S H, iMap S H, jMap S H, dMap S H,
    fun n z x hz hx => rb_conj hz hx, fun n x y => ⟨rc_mul x.2 y.2, rfl⟩,
    fun n x => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩, ?_,
    ex1 S H, ex2 S H, ex3 S H⟩
  intro n hn u v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact pirel_comm S H m u v

/-! Part 3a: simplicial abelianization -/

def ofMH {A B : Type} [Group A] [Group B] (f : A →* B) : GroupHom A B := ⟨f, f.map_mul⟩

theorem ab_surj {G : Type} [Group G] (x : Abelianization G) : ∃ y, Abelianization.of y = x := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x
  exact ⟨y, hy⟩

def abGroup (S : SimplicialGroup) : SimplicialGroup where
  G n := Abelianization (S.G n)
  grp n := inferInstance
  d n i hi := ofMH (Abelianization.map (toMH (S.d n i hi)))
  s n i hi := ofMH (Abelianization.map (toMH (S.s n i hi)))
  d_d n i j hi hj hij x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.d_d n i j hi hj hij y)
  s_s n i j hi hj hij x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.s_s n i j hi hj hij y)
  d_s_lt m i j hi hj hij x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.d_s_lt m i j hi hj hij y)
  d_s_eq n j hj x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.d_s_eq n j hj y)
  d_s_succ n j hj x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.d_s_succ n j hj y)
  d_s_gt m i j hi hj hij x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact congrArg Abelianization.of (S.d_s_gt m i j hi hj hij y)

def abQ (S : SimplicialGroup) : SimplicialHom S (abGroup S) where
  level n := ofMH Abelianization.of
  comm_d n i hi x := rfl
  comm_s n i hi x := rfl

def abLift (S C : SimplicialGroup) (hC : IsSimplicialAbelian C) (f : SimplicialHom S C) :
    SimplicialHom (abGroup S) C where
  level n := @ofMH _ _ _ (C.grp n)
    (@Abelianization.lift (S.G n) _ (C.G n) { C.grp n with mul_comm := hC n } (toMH (f.level n)))
  comm_d n i hi x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact f.comm_d n i hi y
  comm_s n i hi x := by
    obtain ⟨y, rfl⟩ := ab_surj x
    exact f.comm_s n i hi y

theorem part3a : ∀ (S : SimplicialGroup),
    ∃ (A : SimplicialGroup) (q : SimplicialHom S A), IsAbelianization S A q := by
  intro S
  refine ⟨abGroup S, abQ S, fun n x y => @mul_comm (Abelianization (S.G n)) _ x y,
    fun C hC f => ⟨⟨abLift S C hC f, fun n x => rfl⟩, ?_⟩⟩
  intro g₁ g₂ h n y
  obtain ⟨x, rfl⟩ := ab_surj y
  exact h n x

/-! Part 3b: relative Moore chains -/

section P3b

variable (A : SimplicialGroup) (B : SimplicialSubgroup A) (hA : IsSimplicialAbelian A)

def chainN (n : Nat) : @NSub {a : A.G n // mooreMem A n a} (mooreGrp A n) :=
  @NSub.mk _ (mooreGrp A n) (fun a => (B.sub n).mem a.1) (B.sub n).one_mem
    (fun hx hy => (B.sub n).mul_mem hx hy) (fun hx => (B.sub n).inv_mem hx)
    (fun z x hx => by
      show (B.sub n).mem (z.1 * x.1 * z.1⁻¹)
      rw [hA n z.1 x.1, mul_inv_cancel_right]
      exact hx)

def grpC (n : Nat) : Group (RelMooreChain A B n) :=
  qGroup (chainN A B hA n) (relChainRel A B n) (fun _ _ => Iff.rfl)

def bd (n : Nat) :
    @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) (grpC A B hA (n + 1))
      (grpC A B hA n) :=
  qhom (chainN A B hA (n + 1)) (relChainRel A B (n + 1)) (fun _ _ => Iff.rfl)
    (chainN A B hA n) (relChainRel A B n) (fun _ _ => Iff.rfl)
    (fun x => ⟨(A.d n 0 (Nat.zero_le _)).toFun x.1, mm_d0' x.2⟩)
    (fun x y => Subtype.ext (gh_mul _ x.1 y.1)) (fun _ hx => B.d_closed n 0 _ _ hx)

theorem bd_mk (n : Nat) (a : {a : A.G (n + 1) // mooreMem A (n + 1) a}) :
    @GroupHom.toFun _ _ (grpC A B hA (n + 1)) (grpC A B hA n) (bd A B hA n) (Quot.mk _ a) =
      Quot.mk (relChainRel A B n) ⟨(A.d n 0 (Nat.zero_le _)).toFun a.1, mm_d0' a.2⟩ := rfl

theorem bd_one_iff (n : Nat) (a : {a : A.G (n + 1) // mooreMem A (n + 1) a}) :
    @GroupHom.toFun _ _ (grpC A B hA (n + 1)) (grpC A B hA n) (bd A B hA n) (Quot.mk _ a) =
      (grpC A B hA n).one ↔ (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a.1) := by
  rw [bd_mk]
  exact qone_iff' (chainN A B hA n) (relChainRel A B n) (fun _ _ => Iff.rfl)

open Classical in
def pg (n : Nat) (a : {a : A.G (n + 1) // mooreMem A (n + 1) a}) : PiRelType A B n :=
  if h : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a.1) then piRelMk A B n ⟨a.1, a.2, h⟩
  else piRelMk A B n ⟨1, rc_one n⟩

theorem pg_pos (n : Nat) (a : {a : A.G (n + 1) // mooreMem A (n + 1) a})
    (h : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a.1)) :
    pg A B n a = piRelMk A B n ⟨a.1, a.2, h⟩ := by
  unfold pg
  exact dif_pos h

theorem pg_resp (n : Nat) (a a' : {a : A.G (n + 1) // mooreMem A (n + 1) a})
    (h : relChainRel A B (n + 1) a a') : pg A B n a = pg A B n a' := by
  have hd : (A.d n 0 (Nat.zero_le _)).toFun a'.1 = (A.d n 0 (Nat.zero_le _)).toFun a.1 *
      (A.d n 0 (Nat.zero_le _)).toFun (a.1⁻¹ * a'.1) := by
    rw [← gh_mul, mul_inv_cancel_left]
  have hB : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun (a.1⁻¹ * a'.1)) :=
    B.d_closed n 0 _ _ h
  by_cases h1 : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a.1)
  · have h2 : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a'.1) := by
      rw [hd]
      exact (B.sub n).mul_mem h1 hB
    rw [pg_pos A B n a h1, pg_pos A B n a' h2]
    apply (qeq (relN A B n) (piRelPairRel A B n) (fun _ _ => Iff.rfl)).mpr
    exact ⟨1, a.1⁻¹ * a'.1, mb_one _, mm_mul (mm_inv a.2) a'.2, h, (one_mul _).symm⟩
  · have h2 : ¬ (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a'.1) := by
      intro h2
      apply h1
      have h3 := (B.sub n).mul_mem h2 ((B.sub n).inv_mem hB)
      rwa [hd, mul_inv_cancel_right] at h3
    unfold pg
    rw [dif_neg h1, dif_neg h2]

def projF (n : Nat) (c : RelMooreChain A B (n + 1)) : PiRelType A B n :=
  Quot.lift (pg A B n) (pg_resp A B n) c

theorem projF_mk (n : Nat) (a : {a : A.G (n + 1) // mooreMem A (n + 1) a})
    (h : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun a.1)) :
    projF A B n (Quot.mk _ a) = piRelMk A B n ⟨a.1, a.2, h⟩ :=
  pg_pos A B n a h

theorem relHom (n : Nat) : IsRelMooreHomology A B n (grpC A B hA (n + 1)) (grpC A B hA n)
    (grpC A B hA (n + 2)) (bd A B hA n) (bd A B hA (n + 1)) (PiRelType A B n)
    (piRelGrp A B n) := by
  dsimp only [IsRelMooreHomology]
  refine ⟨fun c => projF A B n c.1, ?_, ?_, ?_, ?_⟩
  · show projF A B n (Quot.mk _ ⟨1, mm_one _⟩) = piRelMk A B n ⟨1, rc_one n⟩
    exact projF_mk A B n ⟨1, mm_one _⟩ (by
      show (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun 1)
      rw [gh_one]
      exact (B.sub n).one_mem)
  · rintro ⟨c, hc⟩ ⟨c', hc'⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    obtain ⟨a', rfl⟩ := Quot.exists_rep c'
    have h1 := (bd_one_iff A B hA n a).mp hc
    have h2 := (bd_one_iff A B hA n a').mp hc'
    have h3 : (B.sub n).mem ((A.d n 0 (Nat.zero_le _)).toFun (a.1 * a'.1)) := by
      rw [gh_mul]
      exact (B.sub n).mul_mem h1 h2
    show projF A B n (Quot.mk _ ⟨a.1 * a'.1, mm_mul a.2 a'.2⟩) =
      (piRelGrp A B n).mul (projF A B n (Quot.mk _ a)) (projF A B n (Quot.mk _ a'))
    rw [projF_mk A B n ⟨a.1 * a'.1, mm_mul a.2 a'.2⟩ h3, projF_mk A B n a h1,
      projF_mk A B n a' h2]
    rfl
  · intro m
    obtain ⟨⟨a, ha⟩, rfl⟩ := Quot.exists_rep m
    exact ⟨⟨Quot.mk _ ⟨a, ha.1⟩, (bd_one_iff A B hA n ⟨a, ha.1⟩).mpr ha.2⟩,
      projF_mk A B n ⟨a, ha.1⟩ ha.2⟩
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep c
    have h1 := (bd_one_iff A B hA n a).mp hc
    show projF A B n (Quot.mk _ a) = (piRelGrp A B n).one ↔
      ∃ y, @GroupHom.toFun _ _ (grpC A B hA (n + 2)) (grpC A B hA (n + 1)) (bd A B hA (n + 1)) y =
        Quot.mk _ a
    rw [projF_mk A B n a h1]
    constructor
    · intro hp
      obtain ⟨b, k, ⟨y0, hy0, hb⟩, hk, hkB, he⟩ :=
        (qone_iff' (relN A B n) (piRelPairRel A B n) (fun _ _ => Iff.rfl)).mp hp
      refine ⟨Quot.mk _ ⟨y0, hy0⟩, ?_⟩
      rw [bd_mk]
      apply (qeq (chainN A B hA (n + 1)) (relChainRel A B (n + 1)) (fun _ _ => Iff.rfl)).mpr
      show (B.sub (n + 1)).mem (((A.d (n + 1) 0 (Nat.zero_le _)).toFun y0)⁻¹ * a.1)
      rw [hb, show a.1 = b * k from he, inv_mul_cancel_left]
      exact hkB
    · rintro ⟨y, hy⟩
      obtain ⟨y0, rfl⟩ := Quot.exists_rep y
      rw [bd_mk] at hy
      have hk := (qeq (chainN A B hA (n + 1)) (relChainRel A B (n + 1))
        (fun _ _ => Iff.rfl)).mp hy
      apply (qone_iff' (relN A B n) (piRelPairRel A B n) (fun _ _ => Iff.rfl)).mpr
      exact ⟨(A.d (n + 1) 0 (Nat.zero_le _)).toFun y0.1,
        ((A.d (n + 1) 0 (Nat.zero_le _)).toFun y0.1)⁻¹ * a.1, ⟨y0.1, y0.2, rfl⟩,
        mm_mul (mm_inv (mm_d0' y0.2)) a.2, hk, by group⟩

end P3b

theorem part3b : ∀ (A : SimplicialGroup) (B : SimplicialSubgroup A), IsSimplicialAbelian A →
       ∃ (grpC : ∀ n, Group (RelMooreChain A B n))
         (bd : ∀ n, @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) (grpC (n + 1)) (grpC n))
         (grpRel : ∀ n, Group (PiRelType A B n)),
         (∀ n (x : {a : A.G (n + 1) // mooreMem A (n + 1) a}),
           ∃ hdx : mooreMem A n ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1),
             (bd n).toFun (relChainMk A B (n + 1) x) =
               relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, hdx⟩) ∧
         (∀ n (x : RelMooreChain A B (n + 2)), (bd n).toFun ((bd (n + 1)).toFun x) = (grpC n).one) ∧
         (∀ n, IsRelMooreHomology A B n (grpC (n + 1)) (grpC n) (grpC (n + 2))
                 (bd n) (bd (n + 1)) (PiRelType A B n) (grpRel n)) := by
  intro A B hA
  refine ⟨grpC A B hA, bd A B hA, piRelGrp A B, fun n x => ⟨mm_d0' x.2, rfl⟩, ?_,
    relHom A B hA⟩
  intro n x
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  show Quot.mk (relChainRel A B n) ⟨(A.d n 0 (Nat.zero_le _)).toFun
      ((A.d (n + 1) 0 (Nat.zero_le _)).toFun a.1), _⟩ = Quot.mk _ ⟨1, mm_one _⟩
  exact congrArg _ (Subtype.ext (d0d0 a.2))

/-! Part 3c: the relative Hurewicz ladder -/

section P3c

variable {S A : SimplicialGroup} (q : SimplicialHom S A) (H : SimplicialSubgroup S)

theorem mm_q {n : Nat} {a : S.G n} (h : mooreMem S n a) :
    mooreMem A n ((q.level n).toFun a) := by
  cases n with
  | zero => trivial
  | succ k => exact mm_intro (fun i h1 h2 => by rw [← q.comm_d, mm_elim h i h1 h2, gh_one])

theorem rc_q {n : Nat} {a : S.G (n + 1)} (h : relCycleMem S H n a) :
    relCycleMem A (imageSubgroup q H) n ((q.level (n + 1)).toFun a) :=
  ⟨mm_q q h.1, ⟨_, h.2, q.comm_d n 0 _ a⟩⟩

theorem rb_q {n : Nat} {a : S.G (n + 1)} (h : relBoundaryMem S H n a) :
    relBoundaryMem A (imageSubgroup q H) n ((q.level (n + 1)).toFun a) := by
  obtain ⟨b, k, ⟨y, hy, rfl⟩, hk, hkH, rfl⟩ := h
  exact ⟨(q.level (n + 1)).toFun ((S.d (n + 1) 0 (Nat.zero_le _)).toFun y),
    (q.level (n + 1)).toFun k,
    ⟨(q.level (n + 2)).toFun y, mm_q q hy, (q.comm_d (n + 1) 0 _ y).symm⟩, mm_q q hk,
    ⟨k, hkH, rfl⟩, gh_mul _ _ _⟩

def hRel (n : Nat) :
    @GroupHom (PiRelType S H n) (PiRelType A (imageSubgroup q H) n) (piRelGrp S H n)
      (piRelGrp A (imageSubgroup q H) n) :=
  qhom (relN S H n) (piRelPairRel S H n) (fun _ _ => Iff.rfl)
    (relN A (imageSubgroup q H) n) (piRelPairRel A (imageSubgroup q H) n) (fun _ _ => Iff.rfl)
    (fun x => ⟨(q.level (n + 1)).toFun x.1, rc_q q H x.2⟩)
    (fun x y => Subtype.ext (gh_mul _ x.1 y.1)) (fun _ hx => rb_q q H hx)

theorem iter_mem {g : S.G 0} (hg : (H.sub 0).mem g) (k : Nat) : (H.sub k).mem (iterS0 S k g) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact H.s_closed k 0 _ _ ih

theorem rc_conjH {n : Nat} {z x : S.G (n + 1)} (hz : (H.sub (n + 1)).mem z)
    (hx : relCycleMem S H n x) : relCycleMem S H n (z * x * z⁻¹) := by
  refine ⟨mm_conjG z hx.1, ?_⟩
  rw [gh_mul, gh_mul, gh_inv]
  exact (H.sub n).mul_mem ((H.sub n).mul_mem (H.d_closed _ _ _ _ hz) hx.2)
    ((H.sub n).inv_mem (H.d_closed _ _ _ _ hz))

end P3c

theorem part3c : ∀ (S A : SimplicialGroup) (q : SimplicialHom S A) (H : SimplicialSubgroup S),
       IsSimplicialAbelian A →
       let Hb := imageSubgroup q H
       ∃ (grpPiS : ∀ n, Group («PiType» S n))
         (grpPiH : ∀ n, Group («PiType» (subSimplicialGroup S H) n))
         (grpPiRel : ∀ n, Group (PiRelType S H n))
         (grpPiA : ∀ n, Group («PiType» A n))
         (grpPiHb : ∀ n, Group («PiType» (subSimplicialGroup A Hb) n))
         (grpPiRelA : ∀ n, Group (PiRelType A Hb n))
         (iS : ∀ n, @GroupHom («PiType» (subSimplicialGroup S H) n) («PiType» S n) (grpPiH n) (grpPiS n))
         (jS : ∀ n, @GroupHom («PiType» S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
         (dS : ∀ n, @GroupHom (PiRelType S H n) («PiType» (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n))
         (iA : ∀ n, @GroupHom («PiType» (subSimplicialGroup A Hb) n) («PiType» A n) (grpPiHb n) (grpPiA n))
         (jA : ∀ n, @GroupHom («PiType» A (n + 1)) (PiRelType A Hb n) (grpPiA (n + 1)) (grpPiRelA n))
         (dA : ∀ n, @GroupHom (PiRelType A Hb n) («PiType» (subSimplicialGroup A Hb) n) (grpPiRelA n) (grpPiHb n))
         (hAbs : ∀ n, @GroupHom («PiType» S n) («PiType» A n) (grpPiS n) (grpPiA n))
         (hSub : ∀ n, @GroupHom («PiType» (subSimplicialGroup S H) n) («PiType» (subSimplicialGroup A Hb) n) (grpPiH n) (grpPiHb n))
         (hRel : ∀ n, @GroupHom (PiRelType S H n) (PiRelType A Hb n) (grpPiRel n) (grpPiRelA n)),
         (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           ∃ hqx : relCycleMem A Hb n ((q.level (n + 1)).toFun x.1),
             (hRel n).toFun (piRelMk S H n x) =
               piRelMk A Hb n ⟨(q.level (n + 1)).toFun x.1, hqx⟩) ∧
         (∀ n x, (hAbs n).toFun ((iS n).toFun x) = (iA n).toFun ((hSub n).toFun x)) ∧
         (∀ n x, (hRel n).toFun ((jS n).toFun x) = (jA n).toFun ((hAbs (n + 1)).toFun x)) ∧
         (∀ n x, (hSub n).toFun ((dS n).toFun x) = (dA n).toFun ((hRel n).toFun x)) ∧
         (∀ (n : Nat) (g : S.G 0) (_ : (H.sub 0).mem g)
           (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           let gS := iterS0 S (n + 1) g
           ∃ hconj : relCycleMem S H n (gS * x.1 * gS⁻¹),
             (hRel n).toFun (piRelMk S H n ⟨gS * x.1 * gS⁻¹, hconj⟩) =
               (hRel n).toFun (piRelMk S H n x)) := by
  intro S A q H hA
  intro Hb
  refine ⟨piGrp S, piGrp (subSimplicialGroup S H), piRelGrp S H, piGrp A,
    piGrp (subSimplicialGroup A Hb), piRelGrp A Hb,
    fun n => trivHom _ _, fun n => trivHom _ _, fun n => trivHom _ _,
    fun n => trivHom _ _, fun n => trivHom _ _, fun n => trivHom _ _,
    fun n => trivHom _ _, fun n => trivHom _ _, hRel q H,
    fun n x => ⟨rc_q q H x.2, rfl⟩, fun n x => rfl, fun n x => gh_one _, fun n x => rfl, ?_⟩
  intro n g hg x gS
  refine ⟨rc_conjH H (iter_mem H hg (n + 1)) x.2, ?_⟩
  show Quot.mk (piRelPairRel A (imageSubgroup q H) n)
      ⟨(q.level (n + 1)).toFun (gS * x.1 * gS⁻¹),
        rc_q q H (rc_conjH H (iter_mem H hg (n + 1)) x.2)⟩ =
    Quot.mk (piRelPairRel A (imageSubgroup q H) n) ⟨(q.level (n + 1)).toFun x.1, rc_q q H x.2⟩
  congr 1
  apply Subtype.ext
  show (q.level (n + 1)).toFun (gS * x.1 * gS⁻¹) = (q.level (n + 1)).toFun x.1
  rw [gh_mul, gh_mul, gh_inv, hA _ ((q.level (n + 1)).toFun gS), mul_inv_cancel_right]

/-! Part 4: Kan loop groups -/

section P4

variable (X : SimplicialSet)

theorem xdd (n i j k : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 2) (hk : j = k + 1) (hij : i < j)
    (x : X.S (n + 2)) :
    X.d n i hi (X.d (n + 1) j hj x) = X.d n k (by omega) (X.d (n + 1) i (by omega) x) := by
  subst hk
  exact X.d_d n i (k + 1) hi hj hij x

theorem xdsl (m i j k : Nat) (hi : i ≤ m + 1) (hj : j ≤ m + 1) (hk : j = k + 1) (hij : i < j)
    (x : X.S (m + 1)) :
    X.d (m + 1) i (by omega) (X.s (m + 1) j hj x) = X.s m k (by omega) (X.d m i hi x) := by
  subst hk
  exact X.d_s_lt m i (k + 1) hi hj hij x

theorem xdsg (m i j k : Nat) (hi : i ≤ m + 2) (hj : j ≤ m + 1) (hk : i = k + 1) (hij : j + 1 < i)
    (x : X.S (m + 1)) :
    X.d (m + 1) i hi (X.s (m + 1) j hj x) = X.s m j (by omega) (X.d m k (by omega) x) := by
  subst hk
  exact X.d_s_gt m (k + 1) j hi hj hij x

def kanRel (n : Nat) : Set (FreeGroup (X.S (n + 1))) :=
  Set.range (fun y : X.S n => FreeGroup.of (X.s n 0 (Nat.zero_le n) y))

abbrev KG (n : Nat) : Type := PresentedGroup (kanRel X n)

def kτ (n : Nat) (x : X.S (n + 1)) : KG X n := PresentedGroup.of x

theorem kτ_s0 (n : Nat) (y : X.S n) {h : 0 ≤ n} : kτ X n (X.s n 0 h y) = 1 :=
  PresentedGroup.one_of_mem ⟨y, rfl⟩

theorem kan_rel_ok {n : Nat} {G : Type} [Group G] (f : X.S (n + 1) → G)
    (hf : ∀ y, f (X.s n 0 (Nat.zero_le n) y) = 1) :
    ∀ r ∈ kanRel X n, FreeGroup.lift f r = 1 := by
  rintro _ ⟨y, rfl⟩
  rw [FreeGroup.lift_apply_of]
  exact hf y

def kanLift {n : Nat} {G : Type} [Group G] (f : X.S (n + 1) → G)
    (hf : ∀ y, f (X.s n 0 (Nat.zero_le n) y) = 1) : KG X n →* G :=
  PresentedGroup.toGroup (kan_rel_ok X f hf)

theorem kanLift_τ {n : Nat} {G : Type} [Group G] (f : X.S (n + 1) → G)
    (hf : ∀ y, f (X.s n 0 (Nat.zero_le n) y) = 1) (x : X.S (n + 1)) :
    kanLift X f hf (kτ X n x) = f x :=
  PresentedGroup.toGroup.of _

theorem kan_ext {n : Nat} {G : Type} [Group G] (φ ψ : KG X n →* G)
    (h : ∀ x, φ (kτ X n x) = ψ (kτ X n x)) (g : KG X n) : φ g = ψ g := by
  have e : φ = ψ := PresentedGroup.ext h
  rw [e]

def kdf (n : Nat) : (i : Nat) → i ≤ n + 1 → X.S (n + 1 + 1) → KG X n
  | 0, _, x => kτ X n (X.d (n + 1) 1 (by omega) x) * (kτ X n (X.d (n + 1) 0 (by omega) x))⁻¹
  | i + 1, h, x => kτ X n (X.d (n + 1) (i + 2) (by omega) x)

theorem kdf_rel (n i : Nat) (hi : i ≤ n + 1) (y : X.S (n + 1)) :
    kdf X n i hi (X.s (n + 1) 0 (Nat.zero_le _) y) = 1 := by
  match i, hi with
  | 0, _ =>
    show kτ X n (X.d (n + 1) 1 _ (X.s (n + 1) 0 _ y)) *
      (kτ X n (X.d (n + 1) 0 _ (X.s (n + 1) 0 _ y)))⁻¹ = 1
    rw [X.d_s_succ (n + 1) 0 (Nat.zero_le _) y, X.d_s_eq (n + 1) 0 (Nat.zero_le _) y,
      mul_inv_cancel]
  | k + 1, h =>
    show kτ X n (X.d (n + 1) (k + 2) _ (X.s (n + 1) 0 _ y)) = 1
    rw [xdsg X n (k + 2) 0 (k + 1) (by omega) (Nat.zero_le _) rfl (by omega) y, kτ_s0]

def kdM (n i : Nat) (hi : i ≤ n + 1) : KG X (n + 1) →* KG X n :=
  kanLift X (kdf X n i hi) (kdf_rel X n i hi)

def ksf (n i : Nat) (hi : i ≤ n) (x : X.S (n + 1)) : KG X (n + 1) :=
  kτ X (n + 1) (X.s (n + 1) (i + 1) (by omega) x)

theorem ksf_rel (n i : Nat) (hi : i ≤ n) (y : X.S n) :
    ksf X n i hi (X.s n 0 (Nat.zero_le n) y) = 1 := by
  show kτ X (n + 1) (X.s (n + 1) (i + 1) _ (X.s n 0 _ y)) = 1
  rw [← X.s_s n 0 i (Nat.zero_le n) hi (Nat.zero_le i) y, kτ_s0]

def ksM (n i : Nat) (hi : i ≤ n) : KG X n →* KG X (n + 1) :=
  kanLift X (ksf X n i hi) (ksf_rel X n i hi)

theorem kd_τ0 (n : Nat) (h : 0 ≤ n + 1) (x : X.S (n + 1 + 1)) :
    kdM X n 0 h (kτ X (n + 1) x) =
      kτ X n (X.d (n + 1) 1 (by omega) x) * (kτ X n (X.d (n + 1) 0 (Nat.zero_le _) x))⁻¹ :=
  kanLift_τ X _ _ x

theorem kd_τS (n i : Nat) (h : i + 1 ≤ n + 1) (x : X.S (n + 1 + 1)) :
    kdM X n (i + 1) h (kτ X (n + 1) x) = kτ X n (X.d (n + 1) (i + 2) (by omega) x) :=
  kanLift_τ X _ _ x

theorem ks_τ (n i : Nat) (h : i ≤ n) (x : X.S (n + 1)) :
    ksM X n i h (kτ X n x) = kτ X (n + 1) (X.s (n + 1) (i + 1) (by omega) x) :=
  kanLift_τ X _ _ x

theorem kdM_idx {n i i' : Nat} {h : i ≤ n + 1} (e : i = i') :
    kdM X n i h = kdM X n i' (by omega) := by
  subst e
  rfl

theorem ksM_idx {n i i' : Nat} {h : i ≤ n} (e : i = i') :
    ksM X n i h = ksM X n i' (by omega) := by
  subst e
  rfl

theorem k_d_d (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 2) (hij : i < j) (g : KG X (n + 2)) :
    kdM X n i hi (kdM X (n + 1) j hj g) =
      kdM X n (j - 1) (by omega) (kdM X (n + 1) i (by omega) g) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [kdM_idx X (show k + 1 - 1 = k by omega)]
  refine kan_ext X ((kdM X n i hi).comp (kdM X (n + 1) (k + 1) hj))
    ((kdM X n k (by omega)).comp (kdM X (n + 1) i (by omega))) (fun x => ?_) g
  simp only [MonoidHom.comp_apply]
  rw [kd_τS X (n + 1) k]
  rcases i with _ | i'
  · rw [kd_τ0, kd_τ0, map_mul, map_inv]
    rcases k with _ | k'
    · rw [kd_τ0, kd_τ0, xdd X (n + 1) 1 (0 + 2) 1 (by omega) (by omega) rfl (by omega) x,
        xdd X (n + 1) 0 (0 + 2) 1 (by omega) (by omega) rfl (by omega) x,
        xdd X (n + 1) 0 1 0 (by omega) (by omega) rfl (by omega) x]
      group
    · rw [kd_τS, kd_τS, xdd X (n + 1) 1 (k' + 1 + 2) (k' + 2) (by omega) (by omega) rfl (by omega) x,
        xdd X (n + 1) 0 (k' + 1 + 2) (k' + 2) (by omega) (by omega) rfl (by omega) x]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [kd_τS, kd_τS, kd_τS,
      xdd X (n + 1) (i' + 2) (k' + 1 + 2) (k' + 2) (by omega) (by omega) rfl (by omega) x]

theorem k_s_s (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) (g : KG X n) :
    ksM X (n + 1) i (by omega) (ksM X n j hj g) =
      ksM X (n + 1) (j + 1) (by omega) (ksM X n i hi g) := by
  refine kan_ext X ((ksM X (n + 1) i (by omega)).comp (ksM X n j hj))
    ((ksM X (n + 1) (j + 1) (by omega)).comp (ksM X n i hi)) (fun x => ?_) g
  simp only [MonoidHom.comp_apply]
  rw [ks_τ, ks_τ, ks_τ, ks_τ, X.s_s (n + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega) x]

theorem k_d_s_lt (m i j : Nat) (hi : i ≤ m + 1) (hj : j ≤ m + 1) (hij : i < j) (g : KG X (m + 1)) :
    kdM X (m + 1) i (by omega) (ksM X (m + 1) j hj g) =
      ksM X m (j - 1) (by omega) (kdM X m i hi g) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [ksM_idx X (show k + 1 - 1 = k by omega)]
  refine kan_ext X ((kdM X (m + 1) i (by omega)).comp (ksM X (m + 1) (k + 1) hj))
    ((ksM X m k (by omega)).comp (kdM X m i hi)) (fun x => ?_) g
  simp only [MonoidHom.comp_apply]
  rw [ks_τ]
  rcases i with _ | i'
  · rw [kd_τ0, kd_τ0, map_mul, map_inv, ks_τ, ks_τ,
      xdsl X (m + 1) 1 (k + 1 + 1) (k + 1) (by omega) (by omega) rfl (by omega) x,
      xdsl X (m + 1) 0 (k + 1 + 1) (k + 1) (by omega) (by omega) rfl (by omega) x]
  · rw [kd_τS, kd_τS, ks_τ,
      xdsl X (m + 1) (i' + 2) (k + 1 + 1) (k + 1) (by omega) (by omega) rfl (by omega) x]

theorem k_d_s_eq (n j : Nat) (hj : j ≤ n) (g : KG X n) :
    kdM X n j (by omega) (ksM X n j hj g) = g := by
  refine kan_ext X ((kdM X n j (by omega)).comp (ksM X n j hj)) (MonoidHom.id _)
    (fun x => ?_) g
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
  rw [ks_τ]
  rcases j with _ | j'
  · rw [kd_τ0, X.d_s_eq (n + 1) 1 (by omega) x,
      xdsl X n 0 1 0 (Nat.zero_le _) (by omega) rfl (by omega) x, kτ_s0, inv_one, mul_one]
  · rw [kd_τS, X.d_s_eq (n + 1) (j' + 2) (by omega) x]

theorem k_d_s_succ (n j : Nat) (hj : j ≤ n) (g : KG X n) :
    kdM X n (j + 1) (by omega) (ksM X n j hj g) = g := by
  refine kan_ext X ((kdM X n (j + 1) (by omega)).comp (ksM X n j hj)) (MonoidHom.id _)
    (fun x => ?_) g
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
  rw [ks_τ, kd_τS, X.d_s_succ (n + 1) (j + 1) (by omega) x]

theorem k_d_s_gt (m i j : Nat) (hi : i ≤ m + 2) (hj : j ≤ m + 1) (hij : j + 1 < i)
    (g : KG X (m + 1)) :
    kdM X (m + 1) i hi (ksM X (m + 1) j hj g) =
      ksM X m j (by omega) (kdM X m (i - 1) (by omega) g) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 + 1 := ⟨i - 2, by omega⟩
  rw [kdM_idx X (show k + 1 + 1 - 1 = k + 1 by omega)]
  refine kan_ext X ((kdM X (m + 1) (k + 1 + 1) hi).comp (ksM X (m + 1) j hj))
    ((ksM X m j (by omega)).comp (kdM X m (k + 1) (by omega))) (fun x => ?_) g
  simp only [MonoidHom.comp_apply]
  rw [ks_τ, kd_τS, kd_τS, ks_τ,
    xdsg X (m + 1) (k + 1 + 2) (j + 1) (k + 2) (by omega) (by omega) rfl (by omega) x]

def kanGroup : SimplicialGroup where
  G n := KG X n
  grp n := inferInstance
  d n i hi := ofMH (kdM X n i hi)
  s n i hi := ofMH (ksM X n i hi)
  d_d n i j hi hj hij g := k_d_d X n i j hi hj hij g
  s_s n i j hi hj hij g := k_s_s X n i j hi hj hij g
  d_s_lt m i j hi hj hij g := k_d_s_lt X m i j hi hj hij g
  d_s_eq n j hj g := k_d_s_eq X n j hj g
  d_s_succ n j hj g := k_d_s_succ X n j hj g
  d_s_gt m i j hi hj hij g := k_d_s_gt X m i j hi hj hij g

theorem kan_isKan : IsKanLoopGroup X (kanGroup X) (kτ X) := by
  refine ⟨fun n y => kτ_s0 X n y, fun n x => kd_τ0 X n _ x, fun n i hi x => kd_τS X n i _ x,
    fun n i hi x => ks_τ X n i hi x, ?_⟩
  intro n H _ f hf
  refine ⟨⟨ofMH (kanLift X f hf), fun x => kanLift_τ X f hf x⟩, ?_⟩
  intro φ₁ φ₂ h g
  exact kan_ext X (toMH φ₁) (toMH φ₂) h g

end P4

def kanιM (X : SimplicialSet) (K : SimplicialSubset X) (n : Nat) :
    KG (subSimplicialSet X K) n →* KG X n :=
  kanLift (subSimplicialSet X K) (fun k => kτ X n k.1) (fun y => kτ_s0 X n y.1)

theorem kanιM_τ (X : SimplicialSet) (K : SimplicialSubset X) (n : Nat)
    (k : (subSimplicialSet X K).S (n + 1)) :
    kanιM X K n (kτ (subSimplicialSet X K) n k) = kτ X n k.1 :=
  kanLift_τ _ _ _ k

def kanι (X : SimplicialSet) (K : SimplicialSubset X) :
    SimplicialHom (kanGroup (subSimplicialSet X K)) (kanGroup X) where
  level n := ofMH (kanιM X K n)
  comm_d n i hi g := by
    refine kan_ext (subSimplicialSet X K) ((kanιM X K n).comp (kdM _ n i hi))
      ((kdM X n i hi).comp (kanιM X K (n + 1))) (fun x => ?_) g
    simp only [MonoidHom.comp_apply]
    rw [kanιM_τ]
    rcases i with _ | i'
    · rw [kd_τ0, kd_τ0, map_mul, map_inv, kanιM_τ, kanιM_τ]
      rfl
    · rw [kd_τS, kd_τS, kanιM_τ]
      rfl
  comm_s n i hi g := by
    refine kan_ext (subSimplicialSet X K) ((kanιM X K (n + 1)).comp (ksM _ n i hi))
      ((ksM X n i hi).comp (kanιM X K n)) (fun x => ?_) g
    simp only [MonoidHom.comp_apply]
    rw [kanιM_τ, ks_τ, ks_τ, kanιM_τ]
    rfl

theorem part4 : ∀ (X : SimplicialSet) (K : SimplicialSubset X),
      ∃ (GX : SimplicialGroup) (τX : ∀ n, X.S (n + 1) → GX.G n)
        (GK : SimplicialGroup) (τK : ∀ n, (subSimplicialSet X K).S (n + 1) → GK.G n)
        (ι : SimplicialHom GK GX),
        IsKanLoopGroup X GX τX ∧
        IsKanLoopGroup (subSimplicialSet X K) GK τK ∧
        (∀ n (k : (subSimplicialSet X K).S (n + 1)),
          (ι.level n).toFun (τK n k) = τX n k.1) := by
  intro X K
  exact ⟨kanGroup X, kτ X, kanGroup (subSimplicialSet X K), kτ (subSimplicialSet X K), kanι X K,
    kan_isKan X, kan_isKan (subSimplicialSet X K), fun n k => kanιM_τ X K n k⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_235470.main :=
  ⟨Sol.part1, Sol.part2, ⟨Sol.part3a, Sol.part3b, Sol.part3c⟩, Sol.part4⟩
