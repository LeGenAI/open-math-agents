import OMAStatements.S_mo_38044

namespace AssociatedStirlingProof

open OMA.S_mo_38044

noncomputable section

/-- Functions `Fin k → Fin n` whose fibers all have cardinality at least `r`. -/
private abbrev GoodFun (r k n : ℕ) : Type :=
  {f : Fin k → Fin n // ∀ j : Fin n, r ≤ Nat.card {x : Fin k // f x = j}}

/-- Equivalence relations on `Fin k` with `n` classes, each of size at least `r`. -/
private abbrev GoodSetoid (r k n : ℕ) : Type :=
  {s : Setoid (Fin k) //
    Nat.card (Quotient s) = n ∧ ∀ x : Fin k, r ≤ Nat.card {y : Fin k // s x y}}

/-- Functions `Fin k → Fin n` whose fiber over each `j` has cardinality `c j`. -/
private abbrev FiberFun (k : ℕ) {n : ℕ} (c : Fin n → ℕ) : Type :=
  {f : Fin k → Fin n // ∀ j : Fin n, Nat.card {x : Fin k // f x = j} = c j}

/-- Valid fiber-size profiles summing to `k` with every entry at least `r`. -/
private abbrev validProfiles (r k n : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n)).piAntidiag k).filter (fun c => ∀ j, r ≤ c j)

private def kerSetoid {α β : Type*} (f : α → β) : Setoid α where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

private def qMk {α : Type*} (s : Setoid α) (a : α) : Quotient s :=
  Quot.mk s.r a

private def qLift {α β : Type*} (s : Setoid α) (f : α → β)
    (hf : ∀ a b, s.r a b → f a = f b) : Quotient s → β :=
  Quot.lift f hf

private lemma qInd {α : Type*} (s : Setoid α) {motive : Quotient s → Prop}
    (h : ∀ a, motive (qMk s a)) (q : Quotient s) : motive q :=
  Quot.ind h q

private lemma qSound {α : Type*} (s : Setoid α) {a b : α} (h : s.r a b) :
    qMk s a = qMk s b :=
  Quot.sound h

private lemma qExact {α : Type*} (s : Setoid α) {a b : α} (h : qMk s a = qMk s b) :
    s.r a b := by
  let P : Quotient s → Prop :=
    Quot.lift (s.r a) fun x y hxy =>
      propext ⟨fun hax => s.iseqv.trans hax hxy, fun hay => s.iseqv.trans hay (s.iseqv.symm hxy)⟩
  have ha : P (qMk s a) := s.iseqv.refl a
  rw [h] at ha
  exact ha

private lemma qMk_surjective {α : Type*} (s : Setoid α) :
    Function.Surjective (qMk s) :=
  fun q => qInd s (motive := fun q' => ∃ a, qMk s a = q')
    (fun a => (⟨a, rfl⟩ : ∃ x, qMk s x = qMk s a)) q

private lemma setoid_r_injective {α : Type*} :
    Function.Injective (fun s : Setoid α => s.r) := by
  intro s₁ s₂ h
  cases s₁
  cases s₂
  cases h
  rfl

private lemma sigma_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (ha : a₁ = a₂) (hb : HEq b₁ b₂) : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst ha
  have h : b₁ = b₂ := eq_of_heq hb
  subst h
  rfl

private def equivPermOfEquiv {α β : Type*} (e : α ≃ β) : (α ≃ β) ≃ Equiv.Perm β where
  toFun f := e.symm.trans f
  invFun g := e.trans g
  left_inv f := by
    apply Equiv.ext
    intro x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv g := by
    apply Equiv.ext
    intro y
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

private lemma goodFun_surjective {r k n : ℕ} (hr : 1 ≤ r) (f : GoodFun r k n) :
    Function.Surjective f.1 := by
  intro j
  have hpos : 0 < Fintype.card {x : Fin k // f.1 x = j} := by
    have hj := f.2 j
    rw [Nat.card_eq_fintype_card] at hj
    omega
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨x, hx⟩

private def kerEquiv {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Surjective f) :
    Quotient (kerSetoid f) ≃ Fin n :=
  Equiv.ofBijective (qLift (kerSetoid f) f fun _ _ h => h)
    ⟨by
       intro q₁ q₂ hq
       obtain ⟨x, rfl⟩ := qMk_surjective (kerSetoid f) q₁
       obtain ⟨y, rfl⟩ := qMk_surjective (kerSetoid f) q₂
       change f x = f y at hq
       exact qSound (kerSetoid f) hq,
     by
       intro j
       obtain ⟨x, hx⟩ := hf j
       exact ⟨qMk (kerSetoid f) x, hx⟩⟩

private lemma equiv_heq_of_setoid_eq {α β : Type*} {s₁ s₂ : Setoid α}
    (hs : s₁ = s₂) (e₁ : Quotient s₁ ≃ β) (e₂ : Quotient s₂ ≃ β)
    (h : ∀ x : α, e₁ (qMk s₁ x) = e₂ (qMk s₂ x)) : HEq e₁ e₂ := by
  subst hs
  apply heq_of_eq
  apply Equiv.ext
  intro q
  obtain ⟨x, rfl⟩ := qMk_surjective s₁ q
  exact h x

private def goodFunToSetoid {r k n : ℕ} (hr : 1 ≤ r) (f : GoodFun r k n) :
    GoodSetoid r k n :=
  ⟨kerSetoid f.1,
   by
     have hsurj := goodFun_surjective hr f
     rw [Nat.card_congr (kerEquiv f.1 hsurj), Nat.card_eq_fintype_card, Fintype.card_fin],
   fun x => by
     let efib : {y : Fin k // (kerSetoid f.1) x y} ≃ {y : Fin k // f.1 y = f.1 x} :=
       { toFun := fun ⟨y, hy⟩ => ⟨y, Eq.symm hy⟩
         invFun := fun ⟨y, hy⟩ => ⟨y, Eq.symm hy⟩
         left_inv := fun ⟨_, _⟩ => rfl
         right_inv := fun ⟨_, _⟩ => rfl }
     rw [Nat.card_congr efib]
     exact f.2 (f.1 x)⟩

private def sigmaToGoodFun {r k n : ℕ}
    (p : Σ s : GoodSetoid r k n, (Quotient s.1 ≃ Fin n)) : GoodFun r k n :=
  ⟨fun x => p.2 (qMk p.1.1 x), fun j => by
    obtain ⟨x₀, hx₀⟩ := qMk_surjective p.1.1 (p.2.symm j)
    let efib : {y : Fin k // p.1.1 x₀ y} ≃ {y : Fin k // p.2 (qMk p.1.1 y) = j} :=
      { toFun := fun ⟨y, hy⟩ =>
          ⟨y, by rw [← qSound p.1.1 hy, hx₀, p.2.apply_symm_apply]⟩
        invFun := fun ⟨y, hy⟩ =>
          ⟨y, by
            have hq : qMk p.1.1 x₀ = qMk p.1.1 y := by
              apply p.2.injective
              rw [hx₀, p.2.apply_symm_apply, hy]
            exact qExact p.1.1 hq⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Nat.card_congr efib]
    exact p.1.2.2 x₀⟩

private def goodFunEquiv (r k n : ℕ) (hr : 1 ≤ r) :
    GoodFun r k n ≃ Σ s : GoodSetoid r k n, (Quotient s.1 ≃ Fin n) where
  toFun f := ⟨goodFunToSetoid hr f, kerEquiv f.1 (goodFun_surjective hr f)⟩
  invFun := sigmaToGoodFun
  left_inv := fun ⟨_, _⟩ => by
    apply Subtype.ext
    funext x
    rfl
  right_inv := fun ⟨⟨s, _, _⟩, e⟩ => by
    have hs_eq : kerSetoid (fun x => e (qMk s x)) = s := by
      apply setoid_r_injective
      funext x y
      apply propext
      constructor
      · intro h
        exact qExact s (e.injective h)
      · intro h
        exact congrArg e (qSound s h)
    refine sigma_eq (Subtype.ext hs_eq) ?_
    exact equiv_heq_of_setoid_eq hs_eq _ _ (fun _ => rfl)

private lemma finite_setoid_fin (k : ℕ) : Finite (Setoid (Fin k)) := by
  classical
  let toBool : Setoid (Fin k) → (Fin k → Fin k → Bool) :=
    fun s x y => if s.r x y then true else false
  refine Finite.of_injective toBool ?_
  intro s₁ s₂ h
  apply setoid_r_injective
  funext x y
  have hxy : (if s₁.r x y then true else false) = (if s₂.r x y then true else false) :=
    congrFun (congrFun h x) y
  apply propext
  by_cases h1 : s₁.r x y <;> by_cases h2 : s₂.r x y
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [if_pos h1, if_neg h2] at hxy; cases hxy
  · rw [if_neg h1, if_pos h2] at hxy; cases hxy
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private def quotientRefEquiv {r k n : ℕ} (s : GoodSetoid r k n) :
    Quotient s.1 ≃ Fin n := by
  haveI : Finite (Quotient s.1) := Finite.of_surjective (qMk s.1) (qMk_surjective s.1)
  letI : Fintype (Quotient s.1) := Fintype.ofFinite (Quotient s.1)
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, s.2.1]

private def sigmaQuotientEquivProd (r k n : ℕ) :
    (Σ s : GoodSetoid r k n, (Quotient s.1 ≃ Fin n)) ≃
      GoodSetoid r k n × Equiv.Perm (Fin n) where
  toFun p := (p.1, equivPermOfEquiv (quotientRefEquiv p.1) p.2)
  invFun q := ⟨q.1, (equivPermOfEquiv (quotientRefEquiv q.1)).symm q.2⟩
  left_inv := fun ⟨s, e⟩ => by
    refine sigma_eq rfl (heq_of_eq ?_)
    exact (equivPermOfEquiv (quotientRefEquiv s)).symm_apply_apply e
  right_inv := fun ⟨s, σ⟩ => by
    refine Prod.ext rfl ?_
    exact (equivPermOfEquiv (quotientRefEquiv s)).apply_symm_apply σ

private lemma card_goodFun_eq_factorial_mul (r k n : ℕ) (hr : 1 ≤ r) :
    Nat.card (GoodFun r k n) = n.factorial * Nat.card (GoodSetoid r k n) := by
  have : Finite (Setoid (Fin k)) := finite_setoid_fin k
  let _ : Fintype (GoodSetoid r k n) := Fintype.ofFinite (GoodSetoid r k n)
  calc Nat.card (GoodFun r k n)
      = Nat.card (GoodSetoid r k n × Equiv.Perm (Fin n)) :=
          Nat.card_congr ((goodFunEquiv r k n hr).trans (sigmaQuotientEquivProd r k n))
    _ = Fintype.card (GoodSetoid r k n × Equiv.Perm (Fin n)) :=
          Nat.card_eq_fintype_card
    _ = Fintype.card (GoodSetoid r k n) * Fintype.card (Equiv.Perm (Fin n)) := by
          rw [Fintype.card_prod]
    _ = Nat.card (GoodSetoid r k n) * n.factorial := by
          rw [Fintype.card_perm, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    _ = n.factorial * Nat.card (GoodSetoid r k n) := mul_comm _ _

private lemma mem_piAntidiag_univ {n k : ℕ} {c : Fin n → ℕ} :
    c ∈ (Finset.univ : Finset (Fin n)).piAntidiag k ↔ ∑ j : Fin n, c j = k := by
  simp [Finset.mem_piAntidiag]

private def fiberCounts {k n : ℕ} (f : Fin k → Fin n) : Fin n → ℕ :=
  fun j => Nat.card {x : Fin k // f x = j}

private def finEquivSigmaFiber {k n : ℕ} (f : Fin k → Fin n) :
    Fin k ≃ Σ j : Fin n, {x : Fin k // f x = j} where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨j, ⟨x, hx⟩⟩ => by subst hx; rfl

private lemma sum_fiberCounts {k n : ℕ} (f : Fin k → Fin n) :
    ∑ j : Fin n, fiberCounts f j = k := by
  have h1 : Fintype.card (Fin k) = Fintype.card (Σ j : Fin n, {x : Fin k // f x = j}) :=
    Fintype.card_congr (finEquivSigmaFiber f)
  rw [Fintype.card_fin, Fintype.card_sigma] at h1
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [fiberCounts]
  exact Nat.card_eq_fintype_card

private lemma fiberFun_heq {k n : ℕ} {c₁ c₂ : Fin n → ℕ} (hc : c₁ = c₂)
    (f₁ : FiberFun k c₁) (f₂ : FiberFun k c₂) (hf : f₁.1 = f₂.1) : HEq f₁ f₂ := by
  subst hc
  exact heq_of_eq (Subtype.ext hf)

private def goodFunEquivSigmaFiber (r k n : ℕ) :
    GoodFun r k n ≃ Σ c : validProfiles r k n, FiberFun k c.1 where
  toFun f :=
    ⟨⟨fiberCounts f.1, by
        rw [Finset.mem_filter, mem_piAntidiag_univ]
        exact ⟨sum_fiberCounts f.1, f.2⟩⟩,
     ⟨f.1, fun _ => rfl⟩⟩
  invFun p :=
    ⟨p.2.1, fun j => by
      rw [p.2.2 j]
      exact (Finset.mem_filter.mp p.1.2).2 j⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨⟨c, _⟩, ⟨f, hf⟩⟩ => by
    have hceq : fiberCounts f = c := funext hf
    refine sigma_eq (Subtype.ext hceq) ?_
    refine fiberFun_heq hceq _ _ ?_
    rfl

private lemma fiber_left_inv_aux {k n : ℕ} {c : Fin n → ℕ}
    (f : Fin k → Fin n)
    (g : (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f x = j}))
    (j : Fin n) (i : Fin (c j)) :
    (⟨f (g j i).1, (g (f (g j i).1)).symm ⟨(g j i).1, rfl⟩⟩ : Σ j : Fin n, Fin (c j)) =
      ⟨j, i⟩ := by
  have haux : ∀ (j' : Fin n) (i' : Fin (c j')) (x : Fin k) (hx : f x = j'),
      g j' i' = ⟨x, hx⟩ →
      (⟨f x, (g (f x)).symm ⟨x, rfl⟩⟩ : Σ j : Fin n, Fin (c j)) = ⟨j', i'⟩ := by
    intro j' i' x hx
    subst hx
    intro h
    rw [← h, (g (f x)).symm_apply_apply]
  exact haux j i (g j i).1 (g j i).2 rfl

private lemma sigma_fin_cast {n : ℕ} {c : Fin n → ℕ} {j : Fin n}
    (p : Σ j : Fin n, Fin (c j)) (hp : p.1 = j) :
    (⟨j, Fin.cast (congrArg c hp) p.2⟩ : Σ j : Fin n, Fin (c j)) = p := by
  rcases p with ⟨j', i'⟩
  dsimp only at hp ⊢
  subst hp
  rfl

private def fiberSigmaToEquiv {k n : ℕ} {c : Fin n → ℕ}
    (p : Σ f : FiberFun k c, (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f.1 x = j})) :
    (Σ j : Fin n, Fin (c j)) ≃ Fin k where
  toFun q := (p.2 q.1 q.2).1
  invFun x := ⟨p.1.1 x, (p.2 (p.1.1 x)).symm ⟨x, rfl⟩⟩
  left_inv := fun ⟨j, i⟩ => fiber_left_inv_aux p.1.1 p.2 j i
  right_inv x := by
    dsimp only
    rw [(p.2 (p.1.1 x)).apply_symm_apply]

private def equivToFiberEquiv {k n : ℕ} {c : Fin n → ℕ}
    (e : (Σ j : Fin n, Fin (c j)) ≃ Fin k) (j : Fin n) :
    Fin (c j) ≃ {x : Fin k // (e.symm x).1 = j} where
  toFun i := ⟨e ⟨j, i⟩, by rw [e.symm_apply_apply]⟩
  invFun x := Fin.cast (congrArg c x.2) (e.symm x.1).2
  left_inv i := Fin.ext (congrArg (fun p : Σ j : Fin n, Fin (c j) => p.2.val)
    (e.symm_apply_apply ⟨j, i⟩))
  right_inv := fun ⟨x, hx⟩ => by
    apply Subtype.ext
    dsimp only
    rw [sigma_fin_cast (e.symm x) hx, e.apply_symm_apply]

private def equivToFiberSigma {k n : ℕ} {c : Fin n → ℕ}
    (e : (Σ j : Fin n, Fin (c j)) ≃ Fin k) :
    Σ f : FiberFun k c, (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f.1 x = j}) :=
  ⟨⟨fun x => (e.symm x).1, fun j => by
      rw [Nat.card_congr (equivToFiberEquiv e j).symm, Nat.card_eq_fintype_card,
        Fintype.card_fin]⟩,
   fun j => equivToFiberEquiv e j⟩

private lemma fiber_g_heq {k n : ℕ} {c : Fin n → ℕ}
    {f₁ f₂ : FiberFun k c} (hf : f₁ = f₂)
    (g₁ : (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f₁.1 x = j}))
    (g₂ : (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f₂.1 x = j}))
    (hg : ∀ j i, (g₁ j i).1 = (g₂ j i).1) : HEq g₁ g₂ := by
  subst hf
  apply heq_of_eq
  funext j
  apply Equiv.ext
  intro i
  exact Subtype.ext (hg j i)

private def fiberFunSigmaEquiv (k : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    (Σ f : FiberFun k c, (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f.1 x = j})) ≃
      ((Σ j : Fin n, Fin (c j)) ≃ Fin k) where
  toFun := fiberSigmaToEquiv
  invFun := equivToFiberSigma
  left_inv := fun ⟨f, g⟩ => by
    have hf : (equivToFiberSigma (fiberSigmaToEquiv ⟨f, g⟩)).1 = f := Subtype.ext rfl
    refine sigma_eq hf ?_
    exact fiber_g_heq hf _ _ (fun _ _ => rfl)
  right_inv e := by
    apply Equiv.ext
    intro ⟨j, i⟩
    rfl

private def fiberRefEquiv {k n : ℕ} {c : Fin n → ℕ}
    (f : FiberFun k c) (j : Fin n) : Fin (c j) ≃ {x : Fin k // f.1 x = j} := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, f.2 j]

private def fiberProdEquivSigma (k : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    FiberFun k c × ((j : Fin n) → Equiv.Perm (Fin (c j))) ≃
      Σ f : FiberFun k c, (j : Fin n) → (Fin (c j) ≃ {x : Fin k // f.1 x = j}) where
  toFun p := ⟨p.1, fun j => (p.2 j).trans (fiberRefEquiv p.1 j)⟩
  invFun q := (q.1, fun j => (q.2 j).trans (fiberRefEquiv q.1 j).symm)
  left_inv := fun ⟨f, σ⟩ => by
    refine Prod.ext rfl ?_
    funext j
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv := fun ⟨f, g⟩ => by
    refine sigma_eq rfl (heq_of_eq ?_)
    funext j
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

private def sigmaFinEquivFin {k n : ℕ} (c : Fin n → ℕ) (hc : ∑ j : Fin n, c j = k) :
    (Σ j : Fin n, Fin (c j)) ≃ Fin k := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_sigma, Fintype.card_fin]
  simpa only [Fintype.card_fin] using hc

private lemma card_fiberFun_mul_prod_factorial {k n : ℕ} (c : Fin n → ℕ)
    (hc : ∑ j : Fin n, c j = k) :
    Fintype.card (FiberFun k c) * ∏ j : Fin n, (c j).factorial = k.factorial := by
  let e : FiberFun k c × ((j : Fin n) → Equiv.Perm (Fin (c j))) ≃ Equiv.Perm (Fin k) :=
    ((fiberProdEquivSigma k c).trans (fiberFunSigmaEquiv k c)).trans
      (equivPermOfEquiv (sigmaFinEquivFin c hc))
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] at hcard
  have hprod : (∏ j : Fin n, Fintype.card (Equiv.Perm (Fin (c j)))) =
      ∏ j : Fin n, (c j).factorial := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hprod] at hcard
  exact hcard

private lemma card_fiberFun_eq_multinomial {k n : ℕ} (c : Fin n → ℕ)
    (hc : ∑ j : Fin n, c j = k) :
    Fintype.card (FiberFun k c) = Nat.multinomial Finset.univ c := by
  have hcard : Fintype.card (FiberFun k c) * ∏ j : Fin n, (c j).factorial = k.factorial :=
    card_fiberFun_mul_prod_factorial c hc
  have hpos : 0 < ∏ j : Fin n, (c j).factorial :=
    Finset.prod_pos fun j _ => Nat.factorial_pos (c j)
  change Fintype.card (FiberFun k c) =
    (∑ j : Fin n, c j).factorial / ∏ j : Fin n, (c j).factorial
  rw [hc, ← hcard]
  exact (Nat.mul_div_cancel (Fintype.card (FiberFun k c)) hpos).symm

private lemma card_goodFun_eq_sum (r k n : ℕ) :
    Nat.card (GoodFun r k n) =
      ∑ c ∈ (Finset.univ : Finset (Fin n)).piAntidiag k with ∀ j, r ≤ c j,
        Nat.multinomial Finset.univ c := by
  calc Nat.card (GoodFun r k n)
      = Nat.card (Σ c : validProfiles r k n, FiberFun k c.1) :=
          Nat.card_congr (goodFunEquivSigmaFiber r k n)
    _ = Fintype.card (Σ c : validProfiles r k n, FiberFun k c.1) :=
          Nat.card_eq_fintype_card
    _ = ∑ c : validProfiles r k n, Fintype.card (FiberFun k c.1) := by
          rw [Fintype.card_sigma]
    _ = ∑ c : validProfiles r k n, Nat.multinomial Finset.univ c.1 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc : ∑ j : Fin n, c.1 j = k :=
            mem_piAntidiag_univ.mp (Finset.mem_filter.mp c.2).1
          exact card_fiberFun_eq_multinomial c.1 hc
    _ = ∑ c ∈ (Finset.univ : Finset (Fin n)).piAntidiag k with ∀ j, r ≤ c j,
          Nat.multinomial Finset.univ c := by
          conv_rhs => rw [← Finset.sum_coe_sort]

end

theorem main_proof : ∀ r k n : ℕ, 1 ≤ r →
    n.factorial * Nat.card {s : Setoid (Fin k) //
        Nat.card (Quotient s) = n ∧ ∀ x : Fin k, r ≤ Nat.card {y : Fin k // s x y}} =
      ∑ c ∈ (Finset.univ : Finset (Fin n)).piAntidiag k with ∀ j, r ≤ c j,
        Nat.multinomial Finset.univ c := by
  intro r k n hr
  rw [← card_goodFun_eq_factorial_mul r k n hr]
  exact card_goodFun_eq_sum r k n

end AssociatedStirlingProof

theorem OMA.solution : type_of% @OMA.S_mo_38044.main := AssociatedStirlingProof.main_proof
