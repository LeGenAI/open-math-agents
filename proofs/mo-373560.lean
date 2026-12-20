import OMAStatements.S_mo_373560

namespace Sol

open OMA.S_mo_373560

theorem par {x y m : ℕ} (h : x + y = m + m) (hx : x % 2 = 1) : y % 2 = 1 := by
  omega

theorem one_odd {x : ℕ} (h : x = 1) : x % 2 = 1 := by
  omega

theorem fr (k : Type) [Field k] (r : ℕ) : Module.finrank k (FreeTerm k r) = r + r := by
  show Module.finrank k ((Fin r → k) × (Fin r → k)) = r + r
  rw [Module.finrank_prod, Module.finrank_fin_fun]

theorem nullity (k : Type) [Field k] (r : ℕ) {W : Type} [AddCommGroup W] [Module k W]
    (f : FreeTerm k r →ₗ[k] W) :
    Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) = r + r :=
  (LinearMap.finrank_range_add_finrank_ker f).trans (fr k r)

theorem ker_odd (k : Type) [Field k] (r : ℕ) {W : Type} [AddCommGroup W] [Module k W]
    (f : FreeTerm k r →ₗ[k] W) (h : Module.finrank k (LinearMap.range f) % 2 = 1) :
    Module.finrank k (LinearMap.ker f) % 2 = 1 :=
  par (nullity k r f) h

theorem not_inj {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (h : Module.finrank k (LinearMap.ker f) % 2 = 1) :
    ¬ Function.Injective f := by
  intro hf
  have hb : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  first
    | (rw [hb, finrank_bot] at h; omega)
    | (simp [hb] at h)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  intro k _ r a d ha h0 hs
  have hr : Module.finrank k (LinearMap.range a) = 1 := by
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_self]
  have hka : Module.finrank k (LinearMap.ker a) % 2 = 1 :=
    Sol.ker_odd k (r 0) a (Sol.one_odd hr)
  have hkd : ∀ n, Module.finrank k (LinearMap.ker (d n)) % 2 = 1 := by
    intro n
    induction n with
    | zero =>
      apply Sol.ker_odd k _ (d 0)
      rw [h0]
      exact hka
    | succ n ih =>
      apply Sol.ker_odd k _ (d (n + 1))
      rw [hs n]
      exact ih
  exact ⟨Sol.not_inj a hka, fun n => Sol.not_inj (d n) (hkd n)⟩
