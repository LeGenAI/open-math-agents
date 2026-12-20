import OMAStatements.S_mo_87155

namespace Sol

noncomputable section

open OMA.S_mo_87155 Polynomial Filter

theorem mem_ring (f : ℚ[X]) (s : ℕ → ℚ) (h : ∀ᶠ n in atTop, s n = f.eval 0) :
    (f, s) ∈ ringOfPairs := h

theorem prop (r : R) : ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 := r.property

theorem axis_v : axis v = X := rfl

theorem mem_y (r : R) : r ∈ y.asIdeal ↔ (axis r).eval 0 = 0 := by
  show r ∈ RingHom.ker origin ↔ _
  rw [RingHom.mem_ker]
  rfl

/-- A polynomial together with its constant sequence of values at zero. -/
def lift (g : ℚ[X]) : R :=
  ⟨(g, fun _ => g.eval 0), mem_ring g (fun _ => g.eval 0) (Eventually.of_forall fun _ => rfl)⟩

theorem axis_lift (g : ℚ[X]) : axis (lift g) = g := rfl

/-- The element `(1, indicator of [N, ∞))`. -/
def tail (N : ℕ) : R :=
  ⟨(1, fun n => if n < N then 0 else 1),
    mem_ring 1 (fun n => if n < N then 0 else 1)
      (eventually_atTop.2 ⟨N, fun n hn => by
        show (if n < N then (0 : ℚ) else 1) = eval 0 1
        rw [if_neg (not_lt.2 hn), eval_one]⟩)⟩

theorem ker_sub (q : Ideal R) (hq : q.IsPrime) (hqy : q ≤ y.asIdeal) (r : R)
    (hr : axis r = 0) : r ∈ q := by
  have hr1 : r.val.1 = 0 := hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (prop r)
  have hmul : r * tail N = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · show r.val.1 * 1 = 0
      rw [hr1, zero_mul]
    · funext n
      show r.val.2 n * (if n < N then (0 : ℚ) else 1) = 0
      by_cases h : n < N
      · rw [if_pos h, mul_zero]
      · rw [if_neg h, mul_one, hN n (not_lt.1 h), hr1, eval_zero]
  have h0 : r * tail N ∈ q := by
    rw [hmul]
    exact q.zero_mem
  rcases hq.mem_or_mem h0 with h | h
  · exact h
  · exfalso
    have h2 := (mem_y _).1 (hqy h)
    have h1 : axis (tail N) = 1 := rfl
    rw [h1, eval_one] at h2
    exact one_ne_zero h2

/-- The kernel of `axis`, the generic point of the line. -/
def p0 : PrimeSpectrum R := ⟨RingHom.ker axis, RingHom.ker_isPrime axis⟩

theorem mem_p0 (r : R) : r ∈ p0.asIdeal ↔ axis r = 0 := by
  show r ∈ RingHom.ker axis ↔ _
  exact RingHom.mem_ker

theorem v_mem_y : v ∈ y.asIdeal := (mem_y v).2 (by rw [axis_v]; exact eval_X)

theorem p0_lt_y : p0 < y := by
  show p0.asIdeal < y.asIdeal
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨fun r hr => ?_, v, v_mem_y, fun h => ?_⟩
  · rw [mem_p0] at hr
    rw [mem_y, hr, eval_zero]
  · rw [mem_p0, axis_v] at h
    exact X_ne_zero h

theorem factor (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ k : ℕ, ∃ g : ℚ[X], p = X ^ k * g ∧ g.eval 0 ≠ 0 := by
  obtain ⟨g, hg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hg hndvd
  refine ⟨rootMultiplicity 0 p, g, hg, ?_⟩
  intro h
  apply hndvd
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  exact h

theorem uniq (q : PrimeSpectrum R) (hq : q < y) : q = p0 := by
  have hle : q.asIdeal ≤ y.asIdeal := hq.le
  have hker : ∀ r : R, axis r = 0 → r ∈ q.asIdeal :=
    fun r hr => ker_sub q.asIdeal q.isPrime hle r hr
  apply PrimeSpectrum.ext
  apply le_antisymm
  · intro r hr
    rw [mem_p0]
    by_contra hne
    obtain ⟨k, g, hg, hg0⟩ := factor (axis r) hne
    have hw : v ^ k * lift g - r ∈ q.asIdeal :=
      hker _ (by rw [map_sub, map_mul, map_pow, axis_v, axis_lift, ← hg, sub_self])
    have hvg : v ^ k * lift g ∈ q.asIdeal := by
      have h3 := q.asIdeal.add_mem hw hr
      rwa [sub_add_cancel] at h3
    have hgq : lift g ∉ q.asIdeal := by
      intro h
      have h4 := (mem_y _).1 (hle h)
      rw [axis_lift] at h4
      exact hg0 h4
    have hvk : v ^ k ∈ q.asIdeal := (q.isPrime.mem_or_mem hvg).resolve_right hgq
    have hvq : v ∈ q.asIdeal := q.isPrime.mem_of_pow_mem k hvk
    have hyq : y.asIdeal ≤ q.asIdeal := by
      intro t ht
      rw [mem_y] at ht
      obtain ⟨t', ht'⟩ : X ∣ axis t := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]
        exact ht
      have h1 : t - v * lift t' ∈ q.asIdeal :=
        hker _ (by rw [map_sub, map_mul, axis_v, axis_lift, ← ht', sub_self])
      have h2 : v * lift t' ∈ q.asIdeal := q.asIdeal.mul_mem_right (lift t') hvq
      have h5 := q.asIdeal.add_mem h1 h2
      rwa [sub_add_cancel] at h5
    exact hq.ne (PrimeSpectrum.ext (le_antisymm hle hyq))
  · intro r hr
    exact hker r ((mem_p0 r).1 hr)

theorem y_max : y.asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective origin
    (fun c => ⟨lift (C c), by show eval 0 (C c) = c; exact eval_C⟩)

theorem closed_le (p : ClosedPart) (hp : p.val ≤ y) : p.val = y := by
  by_contra hne
  have h := uniq p.val (lt_of_le_of_ne hp hne)
  have hv : v ∈ p.val.asIdeal := p.property
  rw [h, mem_p0, axis_v] at hv
  exact X_ne_zero hv

/-- Evaluation of the sequence part at `n`. -/
def evn (n : ℕ) : R →+* ℚ where
  toFun r := r.val.2 n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The isolated point number `n`. -/
def pn (n : ℕ) : PrimeSpectrum R := ⟨RingHom.ker (evn n), RingHom.ker_isPrime _⟩

theorem mem_pn (n : ℕ) (r : R) : r ∈ (pn n).asIdeal ↔ r.val.2 n = 0 := by
  show r ∈ RingHom.ker (evn n) ↔ _
  exact RingHom.mem_ker

theorem v_mem_pn (n : ℕ) : v ∈ (pn n).asIdeal := (mem_pn n v).2 rfl

/-- The element `(0, indicator of {n})`. -/
def spike (n : ℕ) : R :=
  ⟨(0, fun m => if m = n then 1 else 0),
    mem_ring 0 (fun m => if m = n then 1 else 0)
      (eventually_atTop.2 ⟨n + 1, fun m hm => by
        show (if m = n then (1 : ℚ) else 0) = eval 0 0
        rw [if_neg (by omega), eval_zero]⟩)⟩

theorem pn_ne_y (n : ℕ) : pn n ≠ y := by
  intro h
  have h1 : spike n ∈ y.asIdeal :=
    (mem_y _).2 (by show eval 0 (0 : ℚ[X]) = 0; exact eval_zero)
  rw [← h, mem_pn] at h1
  have h2 : (spike n).val.2 n = 1 := by
    show (if n = n then (1 : ℚ) else 0) = 1
    rw [if_pos rfl]
  rw [h2] at h1
  exact one_ne_zero h1

theorem sec_zero (f : Sections ClosedPart (fun p => p.val)) (p : ClosedPart) :
    Subtype.val f p = 0 := by
  obtain ⟨fv, hloc, hvan⟩ := f
  show fv p = 0
  by_cases hp : p.val = y
  · obtain ⟨r, hr, hc⟩ := hloc p
    have hr2 : r ∉ p.val.asIdeal := hr
    have hr' : eval 0 (axis r) ≠ 0 := by
      intro h0
      apply hr2
      rw [hp]
      exact (mem_y r).2 h0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (prop r)
    let qN : ClosedPart := ⟨pn N, v_mem_pn N⟩
    have hrN : r ∉ (pn N).asIdeal := by
      intro h
      rw [mem_pn, hN N le_rfl] at h
      exact hr' h
    have e1 : fv qN = fv p := hc qN hrN
    have e2 : fv qN = 0 := hvan qN (pn_ne_y N)
    exact e1.symm.trans e2
  · exact hvan p hp

theorem claim4 : Subsingleton (Sections ClosedPart (fun p => p.val)) :=
  ⟨fun f g => Subtype.ext (funext fun p => (sec_zero f p).trans (sec_zero g p).symm)⟩

theorem local_eq (p : LocalPart) : p.val.val = y := closed_le p.val p.property

/-- The constant section with value `c`. -/
def secConst (c : ZMod 2) : Sections LocalPart (fun p => p.val.val) :=
  Subtype.mk (fun _ => c)
    ⟨fun p => ⟨1, fun h => p.val.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h),
      fun _ _ => rfl⟩,
     fun p hp => absurd (local_eq p) hp⟩

/-- The closed point `y` as a point of the local part. -/
def yL : LocalPart := ⟨⟨y, v_mem_y⟩, le_rfl⟩

theorem claim5 : Nontrivial (Sections LocalPart (fun p => p.val.val)) :=
  ⟨⟨secConst 0, secConst 1, fun h => by
    have h' : (0 : ZMod 2) = 1 :=
      congrArg (fun f : Sections LocalPart (fun p => p.val.val) => Subtype.val f yL) h
    exact absurd h' (by decide)⟩⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_87155.main :=
  ⟨Sol.y_max, ⟨Sol.p0, Sol.p0_lt_y, fun q hq => Sol.uniq q hq⟩, Sol.closed_le, Sol.claim4,
    Sol.claim5⟩
