import OMAStatements.S_mo_415632

namespace IntegralPolynomialExample

open OMA.S_mo_415632

-- Polynomial functions over the integers, in Horner form.
abbrev F := ℤ → ℤ
def K (a : ℤ) : F := fun _ => a
def T : F := fun x => x

-- The degree is at most n and the coefficient in position n is a.
def Form : ℕ → F → ℤ → Prop
  | 0, f, a => f = K a
  | n + 1, f, a => ∃ b g, Form n g a ∧ f = K b + T * g

namespace Form

variable {n m : ℕ} {f g : F} {a b : ℤ}

theorem z (n : ℕ) : Form n 0 0 := by
  induction n with
  | zero => exact Eq.refl (K 0)
  | succ n ih =>
    exact ⟨0, 0, ih, by rw [mul_zero, add_zero] <;> rfl⟩

theorem up (h : Form n f a) : Form (n+1) f 0 := by
  induction n generalizing f with
  | zero =>
    change f = K a at h
    exact ⟨a, 0, z 0, by rw [mul_zero, add_zero]; exact h⟩
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := h
    exact ⟨c, u, @ih u hu, rfl⟩

theorem pad (h : Form n f a) (l : n < m) : Form m f 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : n = m
    · subst m
      exact h.up
    · exact (ih (by omega)).up

theorem down (h : Form (n+1) f 0) : ∃ c, Form n f c := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, u, hu, rfl⟩ := h
    change u = 0 at hu
    refine ⟨c, ?_⟩
    change K c + T * u = K c
    rw [hu, mul_zero, add_zero]
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := h
    obtain ⟨d, hd⟩ := @ih u hu
    exact ⟨d, c, u, hd, rfl⟩

theorem add (hf : Form n f a) (hg : Form n g b) : Form n (f+g) (a+b) := by
  induction n generalizing f g with
  | zero =>
    change f = K a at hf
    change g = K b at hg
    subst f
    subst g
    exact Eq.refl (K (a+b))
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := hf
    obtain ⟨d, v, hv, rfl⟩ := hg
    refine ⟨c+d, u+v, @ih u v hu hv, ?_⟩
    rw [show K (c+d) = K c + K d from rfl]
    ring

theorem neg (h : Form n f a) : Form n (-f) (-a) := by
  induction n generalizing f with
  | zero =>
    change f = K a at h
    subst f
    exact Eq.refl (K (-a))
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := h
    refine ⟨-c, -u, @ih u hu, ?_⟩
    rw [show K (-c) = -K c from rfl]
    ring

theorem scale (c : ℤ) (h : Form n f a) : Form n (K c * f) (c*a) := by
  induction n generalizing f with
  | zero =>
    change f = K a at h
    subst f
    exact Eq.refl (K (c*a))
  | succ n ih =>
    obtain ⟨d, u, hu, rfl⟩ := h
    refine ⟨c*d, K c * u, @ih u hu, ?_⟩
    rw [show K (c*d) = K c * K d from rfl]
    ring

theorem shift (h : Form n f a) : Form (n+1) (T*f) a :=
  ⟨0, f, h, (zero_add _).symm⟩

theorem mul (hf : Form n f a) (hg : Form m g b) : Form (n+m) (f*g) (a*b) := by
  induction n generalizing f with
  | zero =>
    change f = K a at hf
    rw [hf, Nat.zero_add]
    exact hg.scale a
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := hf
    rw [Nat.succ_add, add_mul, mul_assoc]
    have h := ((hg.scale c).pad (show m < n + m + 1 by omega)).add (@ih u hu).shift
    rw [zero_add] at h
    exact h

theorem vanish (h : Form n f a) (hf : ∀ x : ℤ, x ≠ 0 → f x = 0) : a = 0 := by
  induction n generalizing f with
  | zero =>
    change f = K a at h
    rw [h] at hf
    exact hf 1 one_ne_zero
  | succ n ih =>
    obtain ⟨c, u, hu, rfl⟩ := h
    have hc : c = 0 := by
      let x : ℤ := ((c.natAbs + 1 : ℕ) : ℤ)
      have hx := hf x (by dsimp [x]; omega)
      change c + x * u x = 0 at hx
      have hd : x ∣ c := ⟨-u x, by rw [mul_neg]; omega⟩
      by_contra hn
      have hl := Int.natAbs_le_of_dvd_ne_zero hd hn
      change c.natAbs + 1 ≤ c.natAbs at hl
      omega
    apply @ih u hu
    intro x hx
    have he := hf x hx
    change c + x * u x = 0 at he
    rw [hc, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left hx

theorem coeff (hf : Form n f a) (hg : Form n f b) : a = b := by
  have h := hf.add hg.neg
  rw [add_neg_cancel] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.vanish (fun _ _ => rfl))

theorem bound (hf : Form n f a) (hg : Form m f b) (hb : b ≠ 0) : m ≤ n := by
  by_contra hn
  exact hb (hg.coeff (hf.pad (by omega)))

theorem trim (h : Form n f a) (hf : f ≠ 0) : ∃ m b, Form m f b ∧ b ≠ 0 := by
  induction n generalizing a with
  | zero =>
    refine ⟨0, a, h, ?_⟩
    rintro rfl
    exact hf h
  | succ n ih =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨c, hc⟩ := h.down
      exact @ih c hc
    · exact ⟨_, _, h, ha⟩

end Form

def polys : Subring F where
  carrier := {f | ∃ n a, Form n f a}
  zero_mem' := ⟨0, 0, Form.z 0⟩
  one_mem' := ⟨0, 1, Eq.refl (K 1)⟩
  neg_mem' := by
    rintro f ⟨n, a, h⟩
    exact ⟨_, _, h.neg⟩
  add_mem' := by
    rintro f g ⟨n, a, h⟩ ⟨m, b, k⟩
    rcases lt_trichotomy n m with l | e | l
    · exact ⟨_, _, (h.pad l).add k⟩
    · subst m
      exact ⟨_, _, h.add k⟩
    · exact ⟨_, _, h.add (k.pad l)⟩
  mul_mem' := by
    rintro f g ⟨n, a, h⟩ ⟨m, b, k⟩
    exact ⟨_, _, h.mul k⟩

abbrev P := ↥polys
def C (a : ℤ) : P := ⟨K a, 0, a, Eq.refl (K a)⟩
def X : P := ⟨T, 1, 1, 0, K 1, Eq.refl (K 1), by
  change T = 0 + T * 1
  rw [zero_add, mul_one]⟩

theorem C_mul (a b : ℤ) : C (a*b) = C a * C b := rfl
theorem C_ne {a : ℤ} (ha : a ≠ 0) : C a ≠ 0 :=
  fun e => ha (congrArg (fun f : P => f.val 0) e)

theorem C_unit {a : ℤ} (ha : IsUnit a) : IsUnit (C a) := by
  obtain ⟨b, h⟩ := isUnit_iff_dvd_one.mp ha
  exact isUnit_iff_dvd_one.mpr ⟨C b, (congrArg C h).trans (C_mul a b)⟩

theorem C_dvd_eval {a : ℤ} {f : P} (h : C a ∣ f) (x : ℤ) : a ∣ f.val x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g.val x, rfl⟩

theorem C_nonunit {a : ℤ} (ha : ¬IsUnit a) : ¬IsUnit (C a) :=
  fun h => ha (isUnit_iff_dvd_one.mpr (C_dvd_eval (isUnit_iff_dvd_one.mp h) 0))

theorem hasForm (f : P) : ∃ n a, Form n f.val a ∧ (f ≠ 0 → a ≠ 0) := by
  by_cases h : f = 0
  · subst f
    exact ⟨0, 0, Form.z 0, fun hn => (hn rfl).elim⟩
  obtain ⟨n, a, ha⟩ : ∃ n a, Form n f.val a := f.property
  obtain ⟨m, b, hb, hne⟩ := ha.trim (fun e => h (Subtype.ext e))
  exact ⟨m, b, hb, fun _ => hne⟩

noncomputable def deg (f : P) := Classical.choose (hasForm f)
noncomputable def lc (f : P) := Classical.choose (Classical.choose_spec (hasForm f))

theorem form (f : P) : Form (deg f) f.val (lc f) :=
  (Classical.choose_spec (Classical.choose_spec (hasForm f))).1

theorem lc_ne {f : P} (h : f ≠ 0) : lc f ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (hasForm f))).2 h

theorem degree_le {f : P} {n : ℕ} {a : ℤ} (h : Form n f.val a) (hf : f ≠ 0) :
    deg f ≤ n := h.bound (form f) (lc_ne hf)

theorem product {f g : P} (hf : f ≠ 0) (hg : g ≠ 0) :
    f*g ≠ 0 ∧ deg (f*g) = deg f + deg g ∧ lc (f*g) = lc f * lc g := by
  have h : Form (deg f + deg g) (f*g).val (lc f * lc g) := (form f).mul (form g)
  have hne := mul_ne_zero (lc_ne hf) (lc_ne hg)
  have hn : f*g ≠ 0 := by
    intro he
    rw [he] at h
    exact hne (h.vanish (fun _ _ => rfl))
  have hd := le_antisymm (degree_le h hn) ((form (f*g)).bound h hne)
  rw [← hd] at h
  exact ⟨hn, hd, (form (f*g)).coeff h⟩

instance polyDomain : IsDomain P := by
  letI : Nontrivial P := ⟨⟨C 1, 0, C_ne one_ne_zero⟩⟩
  letI : NoZeroDivisors P := ⟨by
    intro f g he
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr (by by_contra hg; exact (product hf hg).1 he)⟩
  exact NoZeroDivisors.to_isDomain _

theorem least {A : Type} (w : A → ℕ) (S : A → Prop) (h : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → w x ≤ w y := by
  classical
  have ex : ∃ i, ∃ x, S x ∧ w x = i := by
    obtain ⟨x, hx⟩ := h
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  exact ⟨x, hx, fun y hy => he.le.trans (Nat.find_min' ex ⟨y, hy, rfl⟩)⟩

theorem wfBySize {A : Type} [CommMonoidWithZero A] (w : A → ℕ)
    (step : ∀ a b : A, a ≠ 0 → b ≠ 0 → ¬IsUnit b → w a < w (a*b)) :
    WfDvdMonoid A := by
  refine ⟨WellFounded.wellFounded_iff_has_min.mpr ?_⟩
  intro s hs
  by_cases h : ∃ x, x ∈ s ∧ x ≠ 0
  · obtain ⟨x, ⟨hx, hn⟩, hmin⟩ := least w (fun x => x ∈ s ∧ x ≠ 0) h
    refine ⟨x, hx, ?_⟩
    rintro y hy ⟨hyn, b, hu, rfl⟩
    have hb : b ≠ 0 := fun he => hn (by rw [he, mul_zero])
    exact Nat.not_lt_of_le (hmin y ⟨hy, hyn⟩) (step y b hyn hb hu)
  · obtain ⟨x, hx⟩ := hs
    exact ⟨x, hx, fun y hy d => h ⟨y, hy, d.1⟩⟩

theorem abs_step (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hu : ¬IsUnit b) :
    a.natAbs < (a*b).natAbs := by
  have h := Int.natAbs_pos.mpr hb
  have h' := mt Int.isUnit_iff_natAbs_eq.mpr hu
  have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < b.natAbs by omega) (Int.natAbs_pos.mpr ha)
  rw [Nat.mul_one] at hlt
  rw [Int.natAbs_mul]
  exact hlt

theorem deg_zero {f : P} (h : deg f = 0) : f = C (lc f) := by
  have e := form f
  rw [h] at e
  exact Subtype.ext e

theorem polyWF : WfDvdMonoid P := by
  apply wfBySize (fun f : P => deg f + (lc f).natAbs)
  intro f g hf hg hu
  change deg f + (lc f).natAbs < deg (f*g) + (lc (f*g)).natAbs
  obtain ⟨_, hd, hl⟩ := product hf hg
  rw [hd, hl]
  by_cases h : deg g = 0
  · have hn : ¬ IsUnit (lc g) := by
      intro u
      apply hu
      rw [deg_zero h]
      exact C_unit u
    have := abs_step _ _ (lc_ne hf) (lc_ne hg) hn
    omega
  · have := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right (lc f) (lc g))
      (mul_ne_zero (lc_ne hf) (lc_ne hg))
    omega

-- A common argument for the ideals {x | p divides x*b}.
theorem dvd_diff {A : Type} [CommRing A] {p x y : A} (hx : p ∣ x) (hy : p ∣ y) :
    p ∣ x - y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u-v, (mul_sub _ _ _).symm⟩

theorem colon_sub {A : Type} [CommRing A] {p b x y : A}
    (hx : p ∣ x*b) (hy : p ∣ y*b) (c d : A) : p ∣ (c*x - d*y)*b := by
  rw [sub_mul, mul_assoc, mul_assoc d]
  exact dvd_diff (dvd_mul_of_dvd_right hx c) (dvd_mul_of_dvd_right hy d)

theorem colon_finish {A : Type} [CommRing A] {p a b g : A}
    (hp : Irreducible p) (hg : p ∣ g*b) (hgp : g ∣ p) (hga : g ∣ a) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.dvd_iff.mp hgp with hu | hassoc
  · exact Or.inr (hu.dvd_mul_left.mp hg)
  · exact Or.inl (dvd_trans hassoc.dvd hga)

theorem int_prime {p : ℤ} (hp : Irreducible p) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
  intro a b hab
  have hpb : p ∣ p*b := dvd_mul_right _ _
  obtain ⟨g, ⟨hg, hn⟩, hmin⟩ := least Int.natAbs (fun x => p ∣ x*b ∧ x ≠ 0)
    ⟨p, hpb, hp.ne_zero⟩
  have divides : ∀ x : ℤ, p ∣ x*b → g ∣ x := by
    intro x hx
    apply Int.dvd_of_emod_eq_zero
    by_contra he
    have hr : p ∣ (x % g)*b := by
      have rem : x % g = x - x / g * g :=
        eq_sub_iff_add_eq.mpr (Int.emod_add_ediv_mul x g)
      rw [rem]
      have H := colon_sub hx hg 1 (x / g)
      rw [one_mul] at H
      exact H
    have hle := hmin (x % g) ⟨hr, he⟩
    apply Nat.not_lt_of_le hle
    apply Int.ofNat_lt.mp
    rw [Int.natAbs_of_nonneg (Int.emod_nonneg x hn)]
    exact Int.emod_lt x hn
  exact colon_finish hp hg (divides p hpb) (divides a hab)

theorem X_ne : X ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg (fun f : P => f.val 1) h)

theorem split_poly (f : P) :
    ∃ u : P, f = C (f.val 0) + X*u ∧ (u ≠ 0 → deg u < deg f) := by
  have h := form f
  generalize hd : deg f = n at h ⊢
  cases n with
  | zero =>
    refine ⟨0, ?_, fun hn => (hn rfl).elim⟩
    rw [mul_zero, add_zero]
    change f.val = K (lc f) at h
    apply Subtype.ext
    change f.val = K (f.val 0)
    rw [h] <;> rfl
  | succ n =>
    obtain ⟨c, v, hv, he⟩ := h
    let u : P := ⟨v, n, lc f, hv⟩
    have e0 : f.val 0 = c := by
      rw [he]
      change c + 0 * v 0 = c
      rw [zero_mul, add_zero]
    refine ⟨u, ?_, fun hn => Nat.lt_succ_of_le (degree_le (f := u) hv hn)⟩
    rw [e0]
    exact Subtype.ext he

theorem X_dvd {f : P} : X ∣ f ↔ f.val 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact zero_mul (g.val 0)
  · intro h
    obtain ⟨u, e, _⟩ := split_poly f
    rw [h, show C 0 = 0 from rfl, zero_add] at e
    exact ⟨u, e⟩

theorem strip_X {p : ℤ} (hp : p ≠ 0) {f : P} (h : C p ∣ X*f) : C p ∣ f := by
  obtain ⟨q, hq⟩ := h
  have he := congrArg (fun t : P => t.val 0) hq
  change 0 * f.val 0 = p * q.val 0 at he
  rw [zero_mul] at he
  obtain ⟨u, rfl⟩ := X_dvd.mpr ((mul_eq_zero.mp he.symm).resolve_left hp)
  rw [mul_left_comm (C p) X] at hq
  exact ⟨u, mul_left_cancel₀ X_ne hq⟩

theorem lower_factor {p : ℤ} (hp : p ≠ 0) {f g : P}
    (hf : ¬ C p ∣ f) (h : C p ∣ f*g) (h0 : p ∣ f.val 0) :
    ∃ u, ¬ C p ∣ u ∧ C p ∣ u*g ∧ deg u < deg f := by
  obtain ⟨u, he, hd⟩ := split_poly f
  obtain ⟨c, hc⟩ := h0
  rw [hc, C_mul] at he
  have hu : ¬ C p ∣ u := by
    rintro ⟨v, hv⟩
    apply hf
    refine ⟨C c + X*v, ?_⟩
    rw [he, hv, mul_add, mul_left_comm X (C p)]
  refine ⟨u, hu, strip_X hp ?_, hd (fun e => hu (e.symm ▸ dvd_zero _))⟩
  have hh := dvd_diff h (dvd_mul_of_dvd_left (dvd_mul_right (C p) (C c)) g)
  rw [he, add_mul, add_sub_cancel_left, mul_assoc X] at hh
  exact hh

theorem const_prime {p : ℤ} (hp : Irreducible p) : Prime (C p) := by
  refine ⟨C_ne hp.ne_zero, C_nonunit hp.not_isUnit, ?_⟩
  intro a b hab
  by_contra h
  have ha : ¬ C p ∣ a := fun e => h (Or.inl e)
  have hb : ¬ C p ∣ b := fun e => h (Or.inr e)
  obtain ⟨⟨f,g⟩, ⟨hf,hg,hfg⟩, hmin⟩ :=
    least (fun z : P × P => deg z.1 + deg z.2)
      (fun z => ¬ C p ∣ z.1 ∧ ¬ C p ∣ z.2 ∧ C p ∣ z.1*z.2)
      ⟨(a,b), ha, hb, hab⟩
  change C p ∣ f*g at hfg
  have h0 : p ∣ f.val 0 * g.val 0 := C_dvd_eval hfg 0
  rcases (int_prime hp).dvd_or_dvd h0 with h1 | h2
  · obtain ⟨u, hu, hd, hl⟩ := lower_factor hp.ne_zero hf hfg h1
    have hle : deg f + deg g ≤ deg u + deg g := hmin (u,g) ⟨hu,hg,hd⟩
    exact Nat.not_lt_of_le hle (Nat.add_lt_add_right hl (deg g))
  · rw [mul_comm f g] at hfg
    obtain ⟨u, hu, hd, hl⟩ := lower_factor hp.ne_zero hg hfg h2
    rw [mul_comm u f] at hd
    have hle : deg f + deg g ≤ deg f + deg u := hmin (f,u) ⟨hf,hu,hd⟩
    exact Nat.not_lt_of_le hle (Nat.add_lt_add_left hl (deg f))

def PrimitivePoly (g : P) : Prop := ∀ q : ℤ, Irreducible q → ¬ C q ∣ g

theorem strip_const {g : P} (hg : PrimitivePoly g) (c : ℤ) :
    c ≠ 0 → ∀ f : P, g ∣ C c * f → g ∣ f := by
  letI : WfDvdMonoid ℤ := wfBySize Int.natAbs abs_step
  refine WfDvdMonoid.induction_on_irreducible
    (motive := fun d : ℤ => d ≠ 0 → ∀ f : P, g ∣ C d * f → g ∣ f) c ?_ ?_ ?_
  · intro h
    exact (h rfl).elim
  · intro d hd _ f h
    exact (C_unit hd).dvd_mul_left.mp h
  · intro d q hd hq ih _ f h
    apply ih hd f
    rw [C_mul, mul_assoc] at h
    obtain ⟨v, he⟩ := h
    have hv : C q ∣ v :=
      ((const_prime hq).dvd_or_dvd (show C q ∣ g*v from ⟨_, he.symm⟩)).resolve_left (hg q hq)
    obtain ⟨t, rfl⟩ := hv
    rw [mul_left_comm g (C q)] at he
    exact ⟨t, mul_left_cancel₀ (C_ne hq.ne_zero) he⟩

theorem monic_form (n : ℕ) : ∃ t : P, Form n t.val 1 := by
  induction n with
  | zero => exact ⟨C 1, Eq.refl (K 1)⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨X*t, ht.shift⟩

theorem reduce_degree {f g : P} (h : deg g ≤ deg f) :
    ∃ d : P, C (lc g)*f - d*g ≠ 0 → deg (C (lc g)*f - d*g) < deg f := by
  obtain ⟨t, ht⟩ := monic_form (deg f - deg g)
  refine ⟨C (lc f)*t, ?_⟩
  let r := C (lc g)*f - C (lc f)*t*g
  change r ≠ 0 → deg r < deg f
  intro hn
  have h₁ : Form (deg f) (C (lc g)*f).val (lc g * lc f) := (form f).scale (lc g)
  have h₂ := (ht.scale (lc f)).mul (form g)
  rw [Nat.sub_add_cancel h, mul_one] at h₂
  have h₃ := h₁.add h₂.neg
  rw [mul_comm (lc g) (lc f), add_neg_cancel] at h₃
  have hr : Form (deg f) r.val 0 := by
    dsimp only [r]
    rw [sub_eq_add_neg]
    exact h₃
  have hl := degree_le hr hn
  exact lt_of_le_of_ne hl (fun he => lc_ne hn ((form r).coeff (he.symm ▸ hr)))

-- In the colon ideal, choose an element of least degree, then minimal
-- under strict divisibility. Saturation by constants makes it primitive.
theorem choose_divisor {p b : P} (hp : p ≠ 0) (hprim : PrimitivePoly p) :
    ∃ g : P, p ∣ g*b ∧ g ≠ 0 ∧ PrimitivePoly g ∧
      ∀ f : P, p ∣ f*b → f ≠ 0 → deg g ≤ deg f := by
  obtain ⟨w, ⟨hw, hw0⟩, hmin⟩ := least deg (fun f => p ∣ f*b ∧ f ≠ 0)
    ⟨p, dvd_mul_right p b, hp⟩
  let S : Set P := {f | p ∣ f*b ∧ f ≠ 0 ∧ deg f = deg w}
  obtain ⟨g, hgS, hsmall⟩ := polyWF.wf.has_min S ⟨w, hw, hw0, rfl⟩
  obtain ⟨hg, hg0, he⟩ : p ∣ g*b ∧ g ≠ 0 ∧ deg g = deg w := hgS
  refine ⟨g, hg, hg0, ?_, fun f hf hn => he.le.trans (hmin f ⟨hf, hn⟩)⟩
  intro q hq hdiv
  obtain ⟨u, hu⟩ := hdiv
  have hu0 : u ≠ 0 := by
    intro e
    exact hg0 (by rw [hu, e, mul_zero])
  have hub : p ∣ u*b := by
    rw [hu, mul_assoc] at hg
    exact strip_const hprim q hq.ne_zero _ hg
  have hd := (product (C_ne hq.ne_zero) hu0).2.1
  rw [← hu] at hd
  have hle := hmin u ⟨hub, hu0⟩
  have huS : u ∈ S := ⟨hub, hu0, by omega⟩
  exact hsmall u huS ⟨hu0, C q, C_nonunit hq.not_isUnit, hu.trans (mul_comm _ _)⟩

theorem divides_colon {p b g : P} (hg : p ∣ g*b) (hg0 : g ≠ 0) (hpr : PrimitivePoly g)
    (hmin : ∀ f : P, p ∣ f*b → f ≠ 0 → deg g ≤ deg f)
    (a : P) (ha : p ∣ a*b) : g ∣ a := by
  by_contra h
  obtain ⟨f, ⟨hf, hbad⟩, hleast⟩ := least deg (fun x => p ∣ x*b ∧ ¬g ∣ x) ⟨a, ha, h⟩
  have hf0 : f ≠ 0 := fun e => hbad (e.symm ▸ dvd_zero _)
  obtain ⟨d, hd⟩ := reduce_degree (hmin f hf hf0)
  let r := C (lc g)*f - d*g
  have hr : p ∣ r*b := colon_sub hf hg (C (lc g)) d
  have hnr : ¬ g ∣ r := by
    intro hr'
    apply hbad
    apply strip_const hpr (lc g) (lc_ne hg0) f
    obtain ⟨v, hv⟩ := hr'
    refine ⟨v+d, ?_⟩
    calc
      C (lc g)*f = r + d*g := (sub_add_cancel _ _).symm
      _ = g*(v+d) := by rw [hv, mul_add, mul_comm d g]
  have hr0 : r ≠ 0 := fun e => hnr (e.symm ▸ dvd_zero _)
  exact Nat.not_lt_of_le (hleast r ⟨hr, hnr⟩) (hd hr0)

theorem poly_prime {p : P} (hp : Irreducible p) : Prime p := by
  by_cases h : PrimitivePoly p
  · refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
    intro a b hab
    obtain ⟨g, hg, hn, hpr, hm⟩ := choose_divisor (b := b) hp.ne_zero h
    exact colon_finish hp hg (divides_colon hg hn hpr hm p (dvd_mul_right p b))
      (divides_colon hg hn hpr hm a hab)
  · have ex : ∃ q : ℤ, Irreducible q ∧ C q ∣ p := by
      by_contra hn
      exact h (fun q hq hd => hn ⟨q, hq, hd⟩)
    obtain ⟨q, hq, hd⟩ := ex
    exact ((const_prime hq).irreducible.associated_of_dvd hp hd).prime (const_prime hq)

theorem polyUFD : UniqueFactorizationMonoid P where
  toIsCancelMulZero := inferInstance
  wf := polyWF.wf
  irreducible_iff_prime {a} := ⟨poly_prime, Prime.irreducible⟩

-- The ideal of polynomial functions with even constant coefficient.
def I : Submodule P P := Submodule.span P ({X, C 2} : Set P)
abbrev V := ↥I

def xGen : V := ⟨X, (Submodule.mem_span_pair (R := P) (x := X) (y := C 2)).mpr
  ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩⟩

def twoGen : V := ⟨C 2, (Submodule.mem_span_pair (R := P) (x := X) (y := C 2)).mpr
  ⟨0, 1, by rw [zero_smul, one_smul, zero_add]⟩⟩

theorem generated (v : V) : ∃ a b : P, a • xGen + b • twoGen = v := by
  have hv : v.val ∈ Submodule.span P ({X, C 2} : Set P) := v.property
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hv
  exact ⟨a, b, Subtype.ext he⟩

theorem finiteV : Module.Finite P V := by
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨{xGen, twoGen}, Set.Finite.insert _ (Set.finite_singleton _), ?_⟩)
  apply top_unique
  intro v _
  exact Submodule.mem_span_pair.mpr (generated v)

theorem even_at_zero (v : V) : (2 : ℤ) ∣ v.val.val 0 := by
  obtain ⟨a, b, rfl⟩ := generated v
  change (2 : ℤ) ∣ a.val 0 * 0 + b.val 0 * 2
  rw [mul_zero, zero_add]
  exact dvd_mul_left _ _

theorem relation (φ : Module.Dual P V) (v : V) :
    X * φ v = v.val * φ xGen := by
  have eq : X • v = v.val • xGen := Subtype.ext (mul_comm X v.val)
  have h := congrArg φ eq
  rw [LinearMap.map_smul, LinearMap.map_smul] at h
  exact h

theorem scalar_form (φ : Module.Dual P V) : ∃ c : P, ∀ v : V, φ v = c*v.val := by
  have h : X ∣ C 2 * φ xGen := ⟨φ twoGen, (relation φ twoGen).symm⟩
  have he := X_dvd.mp h
  change (2 : ℤ) * (φ xGen).val 0 = 0 at he
  obtain ⟨c, hc⟩ := X_dvd.mpr ((mul_eq_zero.mp he).resolve_left (by decide))
  refine ⟨c, fun v => mul_left_cancel₀ X_ne ?_⟩
  rw [relation φ v, hc, mul_left_comm v.val X, mul_comm v.val c]

noncomputable def firstDual : P ≃ₗ[P] Module.Dual P V := by
  let L := LinearMap.toSpanSingleton P (Module.Dual P V) I.subtype
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg (fun φ : Module.Dual P V => φ xGen) h
    exact mul_right_cancel₀ X_ne (show a * X = b * X from he)
  · intro φ
    obtain ⟨c, hc⟩ := scalar_form φ
    exact ⟨c, LinearMap.ext fun v => (hc v).symm⟩

noncomputable def secondDual : Module.Dual P (Module.Dual P V) ≃ₗ[P] P :=
  firstDual.dualMap.trans (LinearMap.ringLmapEquivSelf P P P)

theorem no_equiv (e : V ≃ₗ[P] P) : False := by
  obtain ⟨c, hc⟩ := scalar_form e.toLinearMap
  obtain ⟨v, hv⟩ := e.surjective 1
  have he : (1 : P) = c*v.val := hv.symm.trans (hc v)
  have h0 : (1 : ℤ) = c.val 0 * v.val.val 0 :=
    congrArg (fun f : P => f.val 0) he
  have hd := dvd_mul_of_dvd_right (even_at_zero v) (c.val 0)
  rw [← h0] at hd
  obtain ⟨k, hk⟩ := hd
  omega

theorem main_proof :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : UniqueFactorizationMonoid R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧
      Module.IsTorsionFree R M ∧
      Nonempty (Module.Dual R M ≃ₗ[R] Module.Dual R (Module.Dual R (Module.Dual R M))) ∧
      IsEmpty (M ≃ₗ[R] Module.Dual R (Module.Dual R M)) := by
  refine ⟨P, inferInstance, polyDomain, polyUFD, V, inferInstance, inferInstance,
    finiteV, inferInstance, ?_, ?_⟩
  · exact ⟨firstDual.symm.trans
      ((LinearMap.ringLmapEquivSelf P P P).symm.trans secondDual.dualMap)⟩
  · exact ⟨fun e => no_equiv (e.trans secondDual)⟩

end IntegralPolynomialExample

theorem OMA.solution : type_of% @OMA.S_mo_415632.main := IntegralPolynomialExample.main_proof
