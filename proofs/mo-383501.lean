import OMAStatements.S_mo_383501
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_383501

variable {A B M : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
  [AddCommGroup M] [Module ℚ M]

/-- Every element of `ℚ[h]` is a scalar plus a multiple of `h`. -/
theorem adjoin_decomp (h β : B) (hβ : β ∈ Algebra.adjoin ℚ ({h} : Set B)) :
    ∃ c : ℚ, ∃ γ : B, β = algebraMap ℚ B c + h * γ := by
  induction hβ using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by rw [map_zero, zero_add, mul_one]⟩
  | algebraMap c => exact ⟨c, 0, by rw [mul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, g1, hx1⟩ := hx
    obtain ⟨c2, g2, hy2⟩ := hy
    refine ⟨c1 + c2, g1 + g2, ?_⟩
    rw [hx1, hy2, map_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c1, g1, hx1⟩ := hx
    obtain ⟨c2, g2, hy2⟩ := hy
    refine ⟨c1 * c2, algebraMap ℚ B c1 * g2 + g1 * algebraMap ℚ B c2 + h * g1 * g2, ?_⟩
    rw [hx1, hy2, map_mul]
    ring

/-- Every class has a lift whose restriction is a scalar. -/
theorem lift_exists (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ) (h z : B)
    (hp : Function.Surjective p) (hK : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hz : d z = 1) (hhz : h * z = 0) (hS : ∀ b, r (j b) = h * b)
    (hG : ∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B)) (x : M) :
    ∃ a, p a = x ∧ Normalized r a := by
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨c, g, hcg⟩ := adjoin_decomp h (r a) (hG a)
  have hdb : d (g - d g • z) = 0 := by
    rw [map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]
  refine ⟨a - j (g - d g • z), ?_, ?_⟩
  · rw [map_sub, (hK _).2 ⟨_, hdb, rfl⟩, sub_zero]
  · show ∃ c : ℚ, r (a - j (g - d g • z)) = algebraMap ℚ B c
    refine ⟨c, ?_⟩
    rw [map_sub, hS, hcg, Algebra.smul_def]
    linear_combination (algebraMap ℚ B (d g)) * hhz

/-- For a normalized left factor, the product only depends on the class of the right factor. -/
theorem indep_right (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ)
    (hK : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hP : ∀ a b, a * j b = j (r a * b)) {a : A} (ha : Normalized r a) {b b' : A}
    (hb : p b = p b') : p (a * b) = p (a * b') := by
  obtain ⟨c, hc⟩ := ha
  have h0 : p (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨e, he, hje⟩ := (hK _).1 h0
  have h1 : a * b = a * b' + j (r a * e) := by
    rw [← hP, hje]
    ring
  have hd : d (r a * e) = 0 := by
    rw [hc, ← Algebra.smul_def, map_smul, he, smul_zero]
  rw [h1, map_add, (hK _).2 ⟨r a * e, hd, rfl⟩, add_zero]

/-- Two normalized lifts of the same class give the same products. -/
theorem indep_left (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ) (h z : B)
    (hK : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hz : d z = 1) (hhz : h * z = 0) (hS : ∀ b, r (j b) = h * b)
    (hP : ∀ a b, a * j b = j (r a * b))
    (hG : ∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B)) {a a' : A} (ha : Normalized r a)
    (ha' : Normalized r a') (hpa : p a = p a') (b : A) : p (a * b) = p (a' * b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := ha'
  have h0 : p (a - a') = 0 := by rw [map_sub, hpa, sub_self]
  obtain ⟨e, he, hje⟩ := (hK _).1 h0
  have hhe1 : h * e = algebraMap ℚ B (c - c') := by
    rw [← hS, hje, map_sub r a a', hc, hc', map_sub (algebraMap ℚ B) c c']
  have h2 : algebraMap ℚ B (c - c') * z = 0 := by
    rw [← hhe1, mul_comm h e, mul_assoc, hhz, mul_zero]
  have h3 : d (algebraMap ℚ B (c - c') * z) = c - c' := by
    rw [← Algebra.smul_def, map_smul, hz, smul_eq_mul, mul_one]
  have hs : c - c' = 0 := by
    calc c - c' = d (algebraMap ℚ B (c - c') * z) := h3.symm
      _ = 0 := by rw [h2, map_zero]
  have hhe : h * e = 0 := by rw [hhe1, hs, map_zero]
  obtain ⟨c0, g, hcg⟩ := adjoin_decomp h (r b) (hG b)
  have hre : r b * e = c0 • e := by
    rw [hcg, Algebra.smul_def]
    linear_combination g * hhe
  have hd : d (r b * e) = 0 := by rw [hre, map_smul, he, smul_zero]
  have h1 : a * b = a' * b + j (r b * e) := by
    rw [← hP, hje]
    ring
  rw [h1, map_add, (hK _).2 ⟨r b * e, hd, rfl⟩, add_zero]

/-- The product of normalized elements is normalized. -/
theorem normalized_mul (r : A →ₐ[ℚ] B) {a b : A} (ha : Normalized r a) (hb : Normalized r b) :
    Normalized r (a * b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]⟩

theorem normalized_one (r : A →ₐ[ℚ] B) : Normalized r 1 :=
  ⟨1, by rw [map_one, map_one]⟩

/-- The rule with normalized-lift choices defines a product. -/
theorem rule_of_lift (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ) (h z : B)
    (hK : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hz : d z = 1) (hhz : h * z = 0) (hS : ∀ b, r (j b) = h * b)
    (hP : ∀ a b, a * j b = j (r a * b))
    (hG : ∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B)) (L : M → A) (hLp : ∀ x, p (L x) = x)
    (hLn : ∀ x, Normalized r (L x)) : ProductRule p r (fun x y => p (L x * L y)) := by
  intro a ha b
  show p (L (p a) * L (p b)) = p (a * b)
  rw [indep_left p j r d h z hK hz hhz hS hP hG (hLn (p a)) ha (hLp (p a)) (L (p b)),
    indep_right p j r d hK hP ha (hLp (p b))]

/-- Any product with the rule has all required properties. -/
theorem props (p : A →ₗ[ℚ] M) (r : A →ₐ[ℚ] B) {C : Type} [CommRing C] [Algebra ℚ C]
    (u : C →ₐ[ℚ] A) (act : C → M → M) (hp : Function.Surjective p)
    (lift : ∀ x, ∃ a, p a = x ∧ Normalized r a)
    (hU : ∀ c, Normalized r (u c)) (hAct : ∀ c a, p (u c * a) = act c (p a))
    (μ : M → M → M) (hrule : ProductRule p r μ) :
    (∀ x, μ (p 1) x = x) ∧
      (∀ x y, μ x y = μ y x) ∧
      (∀ x y w, μ (μ x y) w = μ x (μ y w)) ∧
      (∀ x y w, μ x (y + w) = μ x y + μ x w) ∧
      (∀ x (q : ℚ) y, μ x (q • y) = q • μ x y) ∧
      (∀ c y, μ (p (u c)) y = act c y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨b, rfl⟩ := hp x
    rw [hrule 1 (normalized_one r) b, one_mul]
  · intro x y
    obtain ⟨a, rfl, ha⟩ := lift x
    obtain ⟨b, rfl, hb⟩ := lift y
    rw [hrule a ha b, hrule b hb a, mul_comm]
  · intro x y w
    obtain ⟨a, rfl, ha⟩ := lift x
    obtain ⟨b, rfl, hb⟩ := lift y
    obtain ⟨c, rfl⟩ := hp w
    rw [hrule a ha b, hrule b hb c, hrule (a * b) (normalized_mul r ha hb) c,
      hrule a ha (b * c), mul_assoc]
  · intro x y w
    obtain ⟨a, rfl, ha⟩ := lift x
    obtain ⟨b, rfl⟩ := hp y
    obtain ⟨c, rfl⟩ := hp w
    rw [← map_add p b c, hrule a ha (b + c), hrule a ha b, hrule a ha c, mul_add, map_add]
  · intro x q y
    obtain ⟨a, rfl, ha⟩ := lift x
    obtain ⟨b, rfl⟩ := hp y
    rw [← map_smul p q b, hrule a ha (q • b), hrule a ha b, mul_smul_comm, map_smul]
  · intro c y
    obtain ⟨b, rfl⟩ := hp y
    rw [hrule (u c) (hU c) b, hAct]

/-- The rule determines the product. -/
theorem uniq (p : A →ₗ[ℚ] M) (r : A →ₐ[ℚ] B) (hp : Function.Surjective p)
    (lift : ∀ x, ∃ a, p a = x ∧ Normalized r a) (μ μ' : M → M → M)
    (h1 : ProductRule p r μ) (h2 : ProductRule p r μ') : μ = μ' := by
  funext x y
  obtain ⟨a, rfl, ha⟩ := lift x
  obtain ⟨b, rfl⟩ := hp y
  rw [h1 a ha b, h2 a ha b]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  intro A B M iA aA iB aB iM mM C iC aC p j r d h z u act hp hK hz hhz hS hP hG hU hAct
  have lift := Sol.lift_exists p j r d h z hp hK hz hhz hS hG
  refine ⟨lift, ?_⟩
  choose L hLp hLn using Sol.lift_exists p j r d h z hp hK hz hhz hS hG
  have hrule := Sol.rule_of_lift p j r d h z hK hz hhz hS hP hG L hLp hLn
  exact ⟨fun x y => p (L x * L y), ⟨hrule, Sol.props p r u act hp lift hU hAct _ hrule⟩,
    fun μ hμ => Sol.uniq p r hp lift μ _ hμ.1 hrule⟩
