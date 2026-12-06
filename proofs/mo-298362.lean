import OMAStatements.S_mo_298362

-- Problem: Finding a cyclic cubic extension of a field
-- Upstream: formal-conjectures statements/mo-298362.lean:0 (declaration OMA.S_mo_298362.main)
-- Credit: @LeGenAI
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Outline. Put `σ = s₁ s₂` (order 3), `g_t = Z³ − t Z² − (t + 3) Z − 1` (`shanks t`) and
`R z = −1 / (z + 1)`; if `z` is a root of `g_t`, then its roots are `z, R z, R² z`.

Part A (`partA`). There are `t : K` and `y : E[Z]` such that `g_t` is irreducible over `E` and
divides `y · y^σ · y^σσ − x`, where `σ` acts on the coefficients. Work in `M₃(E)`.

1. `ι a = diag (a, σ a, σ² a)` (`iota`) and `Π = [[0,1,0],[0,0,1],[x,0,0]]` (`PiM`) satisfy
   `Π ι(a) = ι(σ a) Π` and `Π³ = x`. The set `A = {m : Π m = m^σ Π}` (`InA`) is a subring that
   contains `ι E`, `Π` and `Π⁻¹`. The rows of `m ∈ A` are `r, S r, S² r` for the `σ`-semilinear
   map `S (r₀, r₁, r₂) = (x σ r₂, σ r₀, σ r₁)` (`Sv`), and `S³ = x`. So the first row determines
   `m`, and `tr m` is fixed by `σ`.
2. A nonzero `m ∈ A` is invertible (`InA.det_ne_zero`): a linear relation among `r, S r, S² r`
   yields `λ` with `λ · σ λ · σ² λ = x` (`lemN1`, `lemN2`), against the hypothesis on `x`.
3. `τ m = P m^{s₁} P⁻¹` with `P = [[1,0,0],[0,0,x],[0,x,0]]` (`tauH`) is a ring automorphism with
   `τ (ι a) = ι (s₁ a)`, `τ Π = Π⁻¹` and `tr (τ m) = s₁ (tr m)`.
4. Linear independence of the automorphisms of `E` (`dedekind_fin`) gives `c ≠ 0` and `d`, both
   fixed by `s₁`, with `c · σ c + σ c · σ² c + σ² c · c = 0` and `σ d + σ² d ≠ 2 d`
   (`galois_data`).
5. `θ = ι(c) (Π + Π⁻¹)` and `δ = ι(d) θ − θ ι(d)` lie in `A` and are fixed by `τ`, and `θ³` is a
   scalar matrix (`theta_cube`). So `θ² δ + θ δ θ + δ θ² = 0`. With `θ₂ = δ θ δ⁻¹` and
   `ζ = θ θ₂⁻¹` this gives `θ₂ ζ θ₂⁻¹ = −1 − ζ⁻¹` (`wed_core`, `wed_rel`). As `det ζ = 1`, the
   identity `M³ − tr(M) M² + tr(adj M) M − det M = 0` (`ch3`) gives `g_t(ζ) = 0` for `t = tr ζ`
   (`shanks_rel`). `t` is fixed by `σ` (as `ζ ∈ A`) and by `s₁` (as `τ ζ = ζ`), so `t ∈ K`, and
   `ζ` is not a scalar matrix, by the choice of `d` (`matrix_main`).
6. `g_t` has no root in `E` (`no_root`). A root `z` is fixed by every involution that fixes `t`
   (`inv_fix_root`), so by `s₁` and `s₁ σ`, hence by `σ`. Then
   `(ζ − z) ((z + 1) ζ + 1) (z ζ + z + 1) = z (z + 1) g_t(ζ) − g_t(z) (ζ² + ζ) = 0`
   with all three factors in `A`, so one factor is zero and `ζ` is a scalar matrix. Therefore
   `g_t` is irreducible over `E`.
7. `Ψ p = ∑ ι(pᵢ) ζⁱ`. The polynomials `p` with `Ψ p = 0` are closed under left multiples
   (`psi_ideal`) and include `g_t`, so no nonzero polynomial of degree less than 3 is among
   them. The first rows of `1, ζ, ζ²` are therefore independent, and step 1 gives `y` of degree
   at most 2 with `Ψ y = Π`. Then `Π Ψ(p) = Ψ(p^σ y)`, so `Ψ (y · y^σ · y^σσ) = Π³ = Ψ x`, and
   the remainder of `y · y^σ · y^σσ − x` modulo `g_t` is zero (`psi_main`).

Part B (`partB`). `L = E[Z] / (g_t)` with `r` the class of `Z`; `[L : K] = 18`. For `j : ZMod 3`
and `h ∈ Gal(E/K)` let `Φ (j, h)` be the `K`-algebra map `L → L` that is `h` on `E` and sends
`r` to `Rʲ r` (`B_Phi`). `Φ` is multiplicative and injective, so `L` has 18 automorphisms over
`K`: `L / K` is Galois with group `ZMod 3 × Gal(E/K)` (`B_Psi`, `B_Psi_bij`), restricting to
`E` through the second factor. The element `(0, σ)` acts on `L` through `σ` on the
coefficients, so for the class `y_L` of `y` Part A gives `y_L · σ y_L · σ² y_L = x`. -/

namespace OMA.P298362

open Polynomial

/-- The polynomial `Z³ − tZ² − (t+3)Z − 1`. -/
noncomputable def shanks {K : Type} [Field K] (t : K) : K[X] :=
  X ^ 3 - C t * X ^ 2 - C (t + 3) * X - 1

section Galois

theorem perm3_rel : ∀ a b : Equiv.Perm (Fin 3), a ≠ 1 → a * a = 1 → b ≠ 1 → b * b = 1 → a ≠ b →
    (a * b) * (a * b) * (a * b) = 1 ∧ a * b * a = a * (a * b * (a * b)) := by
  decide

theorem perm3_inj : ∀ a b : Equiv.Perm (Fin 3), a ≠ 1 → a * a = 1 → b ≠ 1 → b * b = 1 → a ≠ b →
    ∀ i j : Fin 6, ![1, a * b, a * b * (a * b), a, a * (a * b), a * (a * b * (a * b))] i =
      ![1, a * b, a * b * (a * b), a, a * (a * b), a * (a * b * (a * b))] j → i = j := by
  decide

theorem perm3_gen : ∀ a b : Equiv.Perm (Fin 3), a ≠ 1 → a * a = 1 → b ≠ 1 → b * b = 1 → a ≠ b →
    ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = a * b ∨ g = a * b * (a * b) ∨ g = a ∨ g = a * (a * b) ∨
      g = a * (a * b * (a * b)) := by
  decide

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Independence of distinct automorphisms, for a family indexed by `Fin n`. -/
theorem dedekind_fin {n : ℕ} (v : Fin n → (E ≃ₐ[K] E)) (hv : Function.Injective v) (c : Fin n → E)
    (i₀ : Fin n) (hc : c i₀ ≠ 0) : ∃ w : E, ∑ i, c i * v i w ≠ 0 := by
  by_contra hcon
  have hall : ∀ w : E, ∑ i, c i * v i w = 0 := by
    intro w
    by_contra h
    exact hcon ⟨w, h⟩
  have hli := (linearIndependent_toLinearMap K E E).comp (fun i => ((v i : E ≃ₐ[K] E) : E →ₐ[K] E))
    (fun i j hij => hv (by
      apply AlgEquiv.ext
      intro a
      exact DFunLike.congr_fun hij a))
  have hsum : ∑ i, c i • ((v i : E →ₐ[K] E).toLinearMap) = 0 := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
      LinearMap.zero_apply]
    exact hall w
  exact hc (Fintype.linearIndependent_iff.1 hli c hsum i₀)

theorem galois_data [FiniteDimensional K E] [IsGalois K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s₁ s₂ : E ≃ₐ[K] E)
    (h1 : s₁ ≠ 1) (h11 : s₁ * s₁ = 1) (h2 : s₂ ≠ 1) (h22 : s₂ * s₂ = 1) (h12 : s₁ ≠ s₂) :
    (∀ a : E, (s₁ * s₂) ((s₁ * s₂) ((s₁ * s₂) a)) = a) ∧
    (∀ a : E, (s₁ * s₂) (s₁ a) = s₁ ((s₁ * s₂) ((s₁ * s₂) a))) ∧
    (∀ a : E, s₁ a = a → (s₁ * s₂) a = a → a ∈ Set.range (algebraMap K E)) ∧
    (∃ c : E, c ≠ 0 ∧ s₁ c = c ∧
      c * (s₁ * s₂) c + (s₁ * s₂) c * (s₁ * s₂) ((s₁ * s₂) c) + (s₁ * s₂) ((s₁ * s₂) c) * c = 0) ∧
    (∃ d : E, s₁ d = d ∧ (s₁ * s₂) d + (s₁ * s₂) ((s₁ * s₂) d) ≠ 2 * d) := by
  have p1 : e s₁ ≠ 1 := fun h => h1 (e.injective (h.trans (map_one e).symm))
  have p2 : e s₁ * e s₁ = 1 := by rw [← map_mul, h11, map_one]
  have p3 : e s₂ ≠ 1 := fun h => h2 (e.injective (h.trans (map_one e).symm))
  have p4 : e s₂ * e s₂ = 1 := by rw [← map_mul, h22, map_one]
  have p5 : e s₁ ≠ e s₂ := fun h => h12 (e.injective h)
  obtain ⟨h3, hbr⟩ := perm3_rel (e s₁) (e s₂) p1 p2 p3 p4 p5
  have hinj := perm3_inj (e s₁) (e s₂) p1 p2 p3 p4 p5
  have hgen := perm3_gen (e s₁) (e s₂) p1 p2 p3 p4 p5
  set σ : E ≃ₐ[K] E := s₁ * s₂ with hσdef
  have hσ3 : σ * σ * σ = 1 := e.injective (by simpa [hσdef, map_mul] using h3)
  have hbr' : σ * s₁ = s₁ * (σ * σ) := e.injective (by simpa [hσdef, map_mul] using hbr)
  have e3 : ∀ a : E, σ (σ (σ a)) = a := fun a => by
    have := DFunLike.congr_fun hσ3 a
    simpa [AlgEquiv.mul_apply] using this
  have eb : ∀ a : E, σ (s₁ a) = s₁ (σ (σ a)) := fun a => by
    have := DFunLike.congr_fun hbr' a
    simpa [AlgEquiv.mul_apply] using this
  have es : ∀ a : E, s₁ (s₁ a) = a := fun a => by
    have := DFunLike.congr_fun h11 a
    simpa [AlgEquiv.mul_apply] using this
  -- the six automorphisms
  let v : Fin 6 → (E ≃ₐ[K] E) := ![1, σ, σ * σ, s₁, s₁ * σ, s₁ * (σ * σ)]
  have hv : Function.Injective v := by
    intro i j hij
    apply hinj i j
    have hev : ∀ k : Fin 6, e (v k) = ![1, e s₁ * e s₂, e s₁ * e s₂ * (e s₁ * e s₂), e s₁,
        e s₁ * (e s₁ * e s₂), e s₁ * (e s₁ * e s₂ * (e s₁ * e s₂))] k := by
      intro k
      fin_cases k <;> simp [v, hσdef, map_mul]
    rw [← hev i, ← hev j, hij]
  refine ⟨e3, eb, ?_, ?_, ?_⟩
  · intro a ha1 haσ
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro f
    have hf := hgen (e f)
    have key : f = 1 ∨ f = σ ∨ f = σ * σ ∨ f = s₁ ∨ f = s₁ * σ ∨ f = s₁ * (σ * σ) := by
      rcases hf with h | h | h | h | h | h
      · exact Or.inl (e.injective (by simpa using h))
      · exact Or.inr (Or.inl (e.injective (by simpa [hσdef, map_mul] using h)))
      · exact Or.inr (Or.inr (Or.inl (e.injective (by simpa [hσdef, map_mul] using h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e.injective h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (e.injective (by simpa [hσdef, map_mul] using h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (e.injective (by simpa [hσdef, map_mul] using h))))))
    rcases key with h | h | h | h | h | h <;> subst h <;>
      simp [AlgEquiv.mul_apply, ha1, haσ]
  · obtain ⟨w, hw⟩ := dedekind_fin v hv ![1, -1, 0, 1, -1, 0] 0 (by simp)
    have hb : w - σ w + s₁ w - s₁ (σ w) ≠ 0 := by
      intro h0
      apply hw
      simp [Fin.sum_univ_six, v, AlgEquiv.mul_apply]
      linear_combination h0
    set b : E := w - σ w + s₁ w - s₁ (σ w) with hbdef
    have hsb : s₁ b = b := by
      simp only [hbdef, map_sub, map_add, es]
      ring
    have htr : b + σ b + σ (σ b) = 0 := by
      simp only [hbdef, map_sub, map_add, eb, e3]
      ring
    have hσb : σ b ≠ 0 := fun h => hb (by simpa using h)
    have hσσb : σ (σ b) ≠ 0 := fun h => hσb (by simpa using h)
    refine ⟨b⁻¹, inv_ne_zero hb, by rw [map_inv₀, hsb], ?_⟩
    simp only [map_inv₀]
    have : b⁻¹ * (σ b)⁻¹ + (σ b)⁻¹ * (σ (σ b))⁻¹ + (σ (σ b))⁻¹ * b⁻¹ =
        (b + σ b + σ (σ b)) * (b⁻¹ * (σ b)⁻¹ * (σ (σ b))⁻¹) := by
      field_simp
      ring
    rw [this, htr, zero_mul]
  · obtain ⟨w, hw⟩ := dedekind_fin v hv ![-2, 1, 1, -2, 1, 1] 1 (by simp)
    refine ⟨w + s₁ w, by simp only [map_add, es]; ring, ?_⟩
    intro h0
    apply hw
    simp only [map_add, eb, e3] at h0
    simp [Fin.sum_univ_six, v, AlgEquiv.mul_apply]
    linear_combination h0

end Galois

end OMA.P298362

namespace OMA.P298362

open Matrix

section Mat

variable {E : Type} [Field E]

/-- `diag(a, σa, σ²a)`. -/
def iota (σ : E →+* E) : E →+* Matrix (Fin 3) (Fin 3) E where
  toFun a := !![a, 0, 0; 0, σ a, 0; 0, 0, σ (σ a)]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem iota_apply (σ : E →+* E) (a : E) :
    iota σ a = !![a, 0, 0; 0, σ a, 0; 0, 0, σ (σ a)] := rfl

def PiM (x : E) : Matrix (Fin 3) (Fin 3) E := !![0, 1, 0; 0, 0, 1; x, 0, 0]

def PiI (x : E) : Matrix (Fin 3) (Fin 3) E := !![0, 0, x⁻¹; 1, 0, 0; 0, 1, 0]

theorem PiM_mul (x : E) (m : Matrix (Fin 3) (Fin 3) E) :
    PiM x * m = !![m 1 0, m 1 1, m 1 2; m 2 0, m 2 1, m 2 2; x * m 0 0, x * m 0 1, x * m 0 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiM, Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_PiM (x : E) (m : Matrix (Fin 3) (Fin 3) E) :
    m * PiM x = !![m 0 2 * x, m 0 0, m 0 1; m 1 2 * x, m 1 0, m 1 1; m 2 2 * x, m 2 0, m 2 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiM, Matrix.mul_apply, Fin.sum_univ_three]

theorem PiM_mul_PiI {x : E} (hx : x ≠ 0) : PiM x * PiI x = 1 := by
  rw [PiM_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiI, hx]

theorem PiI_mul_PiM {x : E} (hx : x ≠ 0) : PiI x * PiM x = 1 := by
  rw [mul_PiM]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiI, hx]

theorem PiM_iota (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) (x a : E) :
    PiM x * iota σ a = iota σ (σ a) * PiM x := by
  rw [PiM_mul, mul_PiM]
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota_apply, hσ3, mul_comm]

theorem PiM_cube (σ : E →+* E) {x : E} (hσx : σ x = x) :
    PiM x * PiM x * PiM x = iota σ x := by
  rw [PiM_mul, mul_PiM]
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota_apply, PiM, hσx]

/-- The subring `A`. -/
def InA (σ : E →+* E) (x : E) (m : Matrix (Fin 3) (Fin 3) E) : Prop :=
  PiM x * m = m.map σ * PiM x

theorem InA.rows {σ : E →+* E} {x : E} {m : Matrix (Fin 3) (Fin 3) E} (h : InA σ x m) :
    (m 1 0 = σ (m 0 2) * x ∧ m 1 1 = σ (m 0 0) ∧ m 1 2 = σ (m 0 1)) ∧
    (m 2 0 = σ (m 1 2) * x ∧ m 2 1 = σ (m 1 0) ∧ m 2 2 = σ (m 1 1)) ∧
    (x * m 0 0 = σ (m 2 2) * x ∧ x * m 0 1 = σ (m 2 0) ∧ x * m 0 2 = σ (m 2 1)) := by
  unfold InA at h
  rw [PiM_mul, mul_PiM] at h
  have e := fun i j => congrFun (congrFun h i) j
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa using e 0 0
  · simpa using e 0 1
  · simpa using e 0 2
  · simpa using e 1 0
  · simpa using e 1 1
  · simpa using e 1 2
  · simpa using e 2 0
  · simpa using e 2 1
  · simpa using e 2 2

theorem InA.one (σ : E →+* E) (x : E) : InA σ x 1 := by
  unfold InA
  rw [Matrix.map_one σ (map_zero σ) (map_one σ), mul_one, one_mul]

theorem InA.zero (σ : E →+* E) (x : E) : InA σ x 0 := by
  unfold InA
  rw [Matrix.map_zero σ (map_zero σ), mul_zero, zero_mul]

theorem InA.add {σ : E →+* E} {x : E} {m n : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (hn : InA σ x n) : InA σ x (m + n) := by
  unfold InA at *
  rw [Matrix.map_add σ (map_add σ), mul_add, add_mul, hm, hn]

theorem InA.sub {σ : E →+* E} {x : E} {m n : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (hn : InA σ x n) : InA σ x (m - n) := by
  unfold InA at *
  rw [Matrix.map_sub σ (map_sub σ), mul_sub, sub_mul, hm, hn]

theorem InA.mul {σ : E →+* E} {x : E} {m n : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (hn : InA σ x n) : InA σ x (m * n) := by
  unfold InA at *
  rw [Matrix.map_mul, ← mul_assoc, hm, mul_assoc, hn, mul_assoc]

theorem InA.inv {σ : E →+* E} {x : E} {m mi : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (h1 : m * mi = 1) (h2 : mi * m = 1) : InA σ x mi := by
  unfold InA at *
  have hmap : mi.map σ * m.map σ = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one σ (map_zero σ) (map_one σ)]
  calc PiM x * mi = (mi.map σ * m.map σ) * (PiM x * mi) := by rw [hmap, one_mul]
    _ = mi.map σ * (m.map σ * PiM x) * mi := by simp only [mul_assoc]
    _ = mi.map σ * (PiM x * m) * mi := by rw [hm]
    _ = mi.map σ * PiM x * (m * mi) := by simp only [mul_assoc]
    _ = mi.map σ * PiM x := by rw [h1, mul_one]

theorem iota_map (σ : E →+* E) (a : E) : (iota σ a).map σ = iota σ (σ a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota_apply]

theorem InA.iota (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) (x a : E) : InA σ x (iota σ a) := by
  unfold InA
  rw [iota_map, PiM_iota σ hσ3]

theorem InA.PiM (σ : E →+* E) {x : E} (hσx : σ x = x) : InA σ x (PiM x) := by
  unfold InA
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.P298362.PiM, hσx]

theorem InA.PiI (σ : E →+* E) {x : E} (hx : x ≠ 0) (hσx : σ x = x) : InA σ x (PiI x) :=
  InA.inv (InA.PiM σ hσx) (PiM_mul_PiI hx) (PiI_mul_PiM hx)

theorem InA.eq_zero_of_row {σ : E →+* E} {x : E} {m : Matrix (Fin 3) (Fin 3) E} (h : InA σ x m)
    (h0 : ∀ j, m 0 j = 0) : m = 0 := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, -⟩ := h.rows
  have r1 : ∀ j, m 1 j = 0 := by
    intro j; fin_cases j <;> simp [a0, a1, a2, h0]
  have r2 : ∀ j, m 2 j = 0 := by
    intro j; fin_cases j <;> simp [b0, b1, b2, r1]
  ext i j
  fin_cases i
  · exact h0 j
  · exact r1 j
  · exact r2 j

theorem InA.trace_fixed {σ : E →+* E} {x : E} (hx : x ≠ 0) {m : Matrix (Fin 3) (Fin 3) E}
    (h : InA σ x m) : σ (Matrix.trace m) = Matrix.trace m := by
  obtain ⟨⟨-, a1, -⟩, ⟨-, -, b2⟩, ⟨c0, -, -⟩⟩ := h.rows
  have c0' : m 0 0 = σ (m 2 2) := by
    have : x * m 0 0 = x * σ (m 2 2) := by rw [c0, mul_comm]
    exact mul_left_cancel₀ hx this
  rw [Matrix.trace_fin_three, map_add, map_add, ← a1, ← b2, ← c0']
  ring

end Mat

end OMA.P298362

namespace OMA.P298362

open Matrix

section LemN

variable {E : Type} [Field E]

/-- The semilinear shift on rows: for `m` in `A`, row `i + 1` is `Sv` of row `i`. -/
def Sv (σ : E →+* E) (x : E) (r : Fin 3 → E) : Fin 3 → E := ![σ (r 2) * x, σ (r 0), σ (r 1)]

theorem Sv_smul (σ : E →+* E) (x a : E) (r : Fin 3 → E) : Sv σ x (a • r) = σ a • Sv σ x r := by
  funext j; fin_cases j <;> simp [Sv, mul_assoc]

theorem Sv_add (σ : E →+* E) (x : E) (r r' : Fin 3 → E) :
    Sv σ x (r + r') = Sv σ x r + Sv σ x r' := by
  funext j; fin_cases j <;> simp [Sv, add_mul]

theorem Sv_cube (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    (r : Fin 3 → E) : Sv σ x (Sv σ x (Sv σ x r)) = x • r := by
  funext j; fin_cases j <;> simp [Sv, hσ3, hσx, mul_comm]

theorem lemN1 (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    {r : Fin 3 → E} (hr : r ≠ 0) {lam : E} (h : Sv σ x r = lam • r) :
    lam * σ lam * σ (σ lam) = x := by
  have E0 : σ (r 2) * x = lam * r 0 := by simpa [Sv] using congrFun h 0
  have E1 : σ (r 0) = lam * r 1 := by simpa [Sv] using congrFun h 1
  have E2 : σ (r 1) = lam * r 2 := by simpa [Sv] using congrFun h 2
  have hr2 : r 2 ≠ 0 := by
    intro h2
    have h1 : r 1 = 0 := by
      have : σ (r 1) = 0 := by rw [E2, h2, mul_zero]
      exact (map_eq_zero σ).1 this
    have h0 : r 0 = 0 := by
      have : σ (r 0) = 0 := by rw [E1, h1, mul_zero]
      exact (map_eq_zero σ).1 this
    apply hr
    funext j; fin_cases j <;> simp [h0, h1, h2]
  have F1 : σ lam * σ (r 1) = σ (σ (r 0)) := by rw [← map_mul, ← E1]
  have F0 : σ (σ lam) * σ (σ (r 0)) = r 2 * x := by
    rw [← map_mul, ← map_mul, ← E0, map_mul, map_mul, hσ3, hσx, hσx]
  have key : lam * σ lam * σ (σ lam) * r 2 = x * r 2 := by
    linear_combination (-(σ lam * σ (σ lam))) * E2 + σ (σ lam) * F1 + F0
  exact mul_right_cancel₀ hr2 key

theorem lemN2 (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    {r : Fin 3 → E} (hno : ¬ ∃ lam : E, Sv σ x r = lam • r) {α β : E}
    (h : Sv σ x (Sv σ x r) = α • r + β • Sv σ x r) : (-β) * σ (-β) * σ (σ (-β)) = x := by
  have hr : r ≠ 0 := by
    intro h0
    apply hno
    refine ⟨0, ?_⟩
    subst h0
    funext j; fin_cases j <;> simp [Sv]
  have h3 : x • r = σ α • Sv σ x r + σ β • (α • r + β • Sv σ x r) := by
    rw [← Sv_cube σ hσ3 hσx r, h, Sv_add, Sv_smul, Sv_smul, h]
  have h4 : (x - σ β * α) • r = (σ α + σ β * β) • Sv σ x r := by
    rw [sub_smul, h3]
    module
  by_cases hc : σ α + σ β * β = 0
  · rw [hc, zero_smul] at h4
    have hx' : x - σ β * α = 0 := by
      by_contra hne
      exact hr ((smul_eq_zero.1 h4).resolve_left hne)
    have hα : α + β * σ (σ β) = 0 := by
      have := congrArg σ (congrArg σ hc)
      simpa only [map_add, map_mul, hσ3, map_zero] using this
    simp only [map_neg]
    linear_combination (-1 : E) * hx' - σ β * hα
  · exfalso
    apply hno
    refine ⟨(σ α + σ β * β)⁻¹ * (x - σ β * α), ?_⟩
    rw [mul_smul, h4, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem InA.det_ne_zero {σ : E →+* E} (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    (hN : ¬ ∃ y : E, y * σ y * σ (σ y) = x) {m : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (hm0 : m ≠ 0) : m.det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, -⟩ := hm.rows
  have h1 : m 1 = Sv σ x (m 0) := by
    funext j; fin_cases j <;> simp [Sv, a0, a1, a2]
  have h2 : m 2 = Sv σ x (Sv σ x (m 0)) := by
    rw [← h1]
    funext j; fin_cases j <;> simp [Sv, b0, b1, b2]
  have hr : m 0 ≠ 0 := by
    intro h0
    apply hm0
    exact hm.eq_zero_of_row (fun j => congrFun h0 j)
  have hcomb : w 0 • m 0 + w 1 • Sv σ x (m 0) + w 2 • Sv σ x (Sv σ x (m 0)) = 0 := by
    rw [← h2, ← h1]
    funext j
    have := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at this
    simpa using this
  by_cases hlam : ∃ lam : E, Sv σ x (m 0) = lam • m 0
  · obtain ⟨lam, hl⟩ := hlam
    exact hN ⟨lam, lemN1 σ hσ3 hσx hr hl⟩
  · by_cases hw2 : w 2 = 0
    · rw [hw2, zero_smul, add_zero] at hcomb
      by_cases hw1 : w 1 = 0
      · rw [hw1, zero_smul, add_zero] at hcomb
        have hw00 : w 0 = 0 := (smul_eq_zero.1 hcomb).resolve_right hr
        apply hw0
        funext j; fin_cases j <;> simp [hw00, hw1, hw2]
      · apply hlam
        refine ⟨-(w 1)⁻¹ * w 0, ?_⟩
        have hb := eq_neg_of_add_eq_zero_right hcomb
        have : Sv σ x (m 0) = (w 1)⁻¹ • (w 1 • Sv σ x (m 0)) := by
          rw [smul_smul, inv_mul_cancel₀ hw1, one_smul]
        rw [this, hb]
        module
    · have hS2 : Sv σ x (Sv σ x (m 0)) =
          (-(w 2)⁻¹ * w 0) • m 0 + (-(w 2)⁻¹ * w 1) • Sv σ x (m 0) := by
        have hb := eq_neg_of_add_eq_zero_right hcomb
        have : Sv σ x (Sv σ x (m 0)) = (w 2)⁻¹ • (w 2 • Sv σ x (Sv σ x (m 0))) := by
          rw [smul_smul, inv_mul_cancel₀ hw2, one_smul]
        rw [this, hb]
        module
      exact hN ⟨_, lemN2 σ hσ3 hσx hlam hS2⟩

/-- Nonzero elements of `A` are invertible, with inverse in `A`. -/
theorem InA.inv_mem {σ : E →+* E} (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    (hN : ¬ ∃ y : E, y * σ y * σ (σ y) = x) {m : Matrix (Fin 3) (Fin 3) E} (hm : InA σ x m)
    (hm0 : m ≠ 0) : m * m⁻¹ = 1 ∧ m⁻¹ * m = 1 ∧ InA σ x m⁻¹ := by
  have hu : IsUnit m.det := isUnit_iff_ne_zero.2 (hm.det_ne_zero hσ3 hσx hN hm0)
  exact ⟨Matrix.mul_nonsing_inv m hu, Matrix.nonsing_inv_mul m hu,
    hm.inv (Matrix.mul_nonsing_inv m hu) (Matrix.nonsing_inv_mul m hu)⟩

end LemN

end OMA.P298362

namespace OMA.P298362

open Matrix

section Wed

theorem wed_core {R : Type} [Ring R] (a ai b bi : R) (ha' : ai * a = 1) (hb : b * bi = 1)
    (hb' : bi * b = 1) (h : a * a + a * b + b * b = 0) : b * a * bi * bi + 1 + b * ai = 0 := by
  have c1 : ∀ r : R, bi * (b * r) = r := fun r => by rw [← mul_assoc, hb', one_mul]
  have c2 : ∀ r : R, ai * (a * r) = r := fun r => by rw [← mul_assoc, ha', one_mul]
  have c3 : ∀ r : R, b * (bi * r) = r := fun r => by rw [← mul_assoc, hb, one_mul]
  have key : (b * a * bi * bi + 1 + b * ai) * (b * b) = b * ai * (a * a + a * b + b * b) := by
    simp only [add_mul, mul_add, mul_assoc, one_mul, c1, c2, hb', mul_one]
  have e : (b * a * bi * bi + 1 + b * ai) =
      (b * a * bi * bi + 1 + b * ai) * (b * b) * (bi * bi) := by
    simp only [mul_assoc, c3, hb, mul_one]
  rw [e, key, h, mul_zero, zero_mul]

theorem wed_rel {R : Type} [Ring R] (a d di ee : R) (hd : d * di = 1) (hd' : di * d = 1)
    (hcomm : a * a * a * ee = ee * (a * a * a)) (hdef : d = ee * a - a * ee) :
    a * a + a * (d * a * di) + (d * a * di) * (d * a * di) = 0 := by
  have h0 : a * a * d + a * d * a + d * a * a = 0 := by
    rw [hdef]
    have e : a * a * (ee * a - a * ee) + a * (ee * a - a * ee) * a + (ee * a - a * ee) * a * a
        = ee * (a * a * a) - a * a * a * ee := by noncomm_ring
    rw [e, hcomm, sub_self]
  have c1 : ∀ r : R, di * (d * r) = r := fun r => by rw [← mul_assoc, hd', one_mul]
  have e : a * a + a * (d * a * di) + (d * a * di) * (d * a * di) =
      (a * a * d + a * d * a + d * a * a) * di := by
    simp only [add_mul, mul_assoc, c1, hd, mul_one]
  rw [e, h0, zero_mul]

variable {E : Type} [Field E]

/-- Cayley–Hamilton for `3 × 3` matrices. -/
theorem ch3 (M : Matrix (Fin 3) (Fin 3) E) :
    M * M * M - M.trace • (M * M) + (M.adjugate).trace • M -
      M.det • (1 : Matrix (Fin 3) (Fin 3) E) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace_fin_three,
      Matrix.adjugate_fin_three, Matrix.det_fin_three] <;> ring

/-- The element `ζ = θ δ θ⁻¹ δ⁻¹`. -/
def zetaM (θ θi δ δi : Matrix (Fin 3) (Fin 3) E) : Matrix (Fin 3) (Fin 3) E :=
  θ * (δ * θi * δi)

theorem shanks_rel (θ θi δ δi ee : Matrix (Fin 3) (Fin 3) E) (h1 : θ * θi = 1) (h2 : θi * θ = 1)
    (h3 : δ * δi = 1) (h4 : δi * δ = 1) (hcomm : θ * θ * θ * ee = ee * (θ * θ * θ))
    (hdef : δ = ee * θ - θ * ee) :
    zetaM θ θi δ δi * zetaM θ θi δ δi * zetaM θ θi δ δi -
        (zetaM θ θi δ δi).trace • (zetaM θ θi δ δi * zetaM θ θi δ δi) -
        ((zetaM θ θi δ δi).trace + 3) • zetaM θ θi δ δi - 1 = 0 ∧
      zetaM θ θi δ δi * (δ * θ * δi * θi) = 1 := by
  have c1 : ∀ r : Matrix (Fin 3) (Fin 3) E, δi * (δ * r) = r := fun r => by
    rw [← mul_assoc, h4, one_mul]
  have c2 : ∀ r : Matrix (Fin 3) (Fin 3) E, θi * (θ * r) = r := fun r => by
    rw [← mul_assoc, h2, one_mul]
  have c3 : ∀ r : Matrix (Fin 3) (Fin 3) E, θ * (θi * r) = r := fun r => by
    rw [← mul_assoc, h1, one_mul]
  have c4 : ∀ r : Matrix (Fin 3) (Fin 3) E, δ * (δi * r) = r := fun r => by
    rw [← mul_assoc, h3, one_mul]
  obtain ⟨b, hb⟩ : ∃ b, b = δ * θ * δi := ⟨_, rfl⟩
  obtain ⟨bi, hbi⟩ : ∃ bi, bi = δ * θi * δi := ⟨_, rfl⟩
  have hbb : b * bi = 1 := by
    rw [hb, hbi]; simp only [mul_assoc, c1, c3, h3]
  have hbb' : bi * b = 1 := by
    rw [hb, hbi]; simp only [mul_assoc, c1, c2, h3]
  have hrel : θ * θ + θ * b + b * b = 0 := by
    rw [hb]; exact wed_rel θ δ δi ee h3 h4 hcomm hdef
  have hcore := wed_core θ θi b bi h2 hbb hbb' hrel
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = θ * bi := ⟨_, rfl⟩
  obtain ⟨ζi, hζi⟩ : ∃ ζi, ζi = b * θi := ⟨_, rfl⟩
  have hz : zetaM θ θi δ δi = ζ := by rw [hζ, hbi, zetaM]
  have hzz : ζ * ζi = 1 := by
    have c5 : ∀ r : Matrix (Fin 3) (Fin 3) E, bi * (b * r) = r := fun r => by
      rw [← mul_assoc, hbb', one_mul]
    rw [hζ, hζi]; simp only [mul_assoc, c5, h1]
  have hzz' : ζi * ζ = 1 := by
    rw [hζ, hζi]; simp only [mul_assoc, c2, hbb]
  have h5 : b * ζ * bi + 1 + ζi = 0 := by
    rw [hζ, hζi]
    simpa only [mul_assoc] using hcore
  have htr : ζi.trace = -3 - ζ.trace := by
    have e := congrArg Matrix.trace h5
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_cycle, hbb', one_mul,
      Matrix.trace_one, Matrix.trace_zero] at e
    simp only [Fintype.card_fin, Nat.cast_ofNat] at e
    linear_combination e
  have hdet : ζ.det = 1 := by
    have e1 : θ.det * θi.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
    have e2 : δ.det * δi.det = 1 := by rw [← Matrix.det_mul, h3, Matrix.det_one]
    rw [hζ, hbi, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    linear_combination (δ.det * δi.det) * e1 + e2
  have hadj : ζ.adjugate = ζi := by
    calc ζ.adjugate = (ζi * ζ) * ζ.adjugate := by rw [hzz', one_mul]
      _ = ζi * (ζ * ζ.adjugate) := by rw [mul_assoc]
      _ = ζi := by rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
  have hch := ch3 ζ
  rw [hadj, htr, hdet, one_smul] at hch
  refine ⟨?_, ?_⟩
  · rw [hz, ← hch]
    module
  · rw [hz]
    have : δ * θ * δi * θi = ζi := by rw [hζi, hb]
    rw [this, hzz]

end Wed

end OMA.P298362

namespace OMA.P298362

open Matrix

section Desc

variable {E : Type} [Field E]

def PM (x : E) : Matrix (Fin 3) (Fin 3) E := !![1, 0, 0; 0, 0, x; 0, x, 0]

def PI (x : E) : Matrix (Fin 3) (Fin 3) E := !![1, 0, 0; 0, 0, x⁻¹; 0, x⁻¹, 0]

theorem PM_mul_PI {x : E} (hx : x ≠ 0) : PM x * PI x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PM, PI, Matrix.mul_apply, Fin.sum_univ_three, hx]

theorem PI_mul_PM {x : E} (hx : x ≠ 0) : PI x * PM x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PM, PI, Matrix.mul_apply, Fin.sum_univ_three, hx]

/-- The descent automorphism `m ↦ P m^τ P⁻¹`. -/
def tauH (τ : E →+* E) (x : E) (m : Matrix (Fin 3) (Fin 3) E) : Matrix (Fin 3) (Fin 3) E :=
  PM x * m.map τ * PI x

theorem tauH_mul (τ : E →+* E) {x : E} (hx : x ≠ 0) (m n : Matrix (Fin 3) (Fin 3) E) :
    tauH τ x (m * n) = tauH τ x m * tauH τ x n := by
  have c : ∀ r : Matrix (Fin 3) (Fin 3) E, PI x * (PM x * r) = r := fun r => by
    rw [← mul_assoc, PI_mul_PM hx, one_mul]
  unfold tauH
  rw [Matrix.map_mul]
  simp only [mul_assoc, c]

theorem tauH_add (τ : E →+* E) (x : E) (m n : Matrix (Fin 3) (Fin 3) E) :
    tauH τ x (m + n) = tauH τ x m + tauH τ x n := by
  unfold tauH
  rw [Matrix.map_add τ (map_add τ), mul_add, add_mul]

theorem tauH_sub (τ : E →+* E) (x : E) (m n : Matrix (Fin 3) (Fin 3) E) :
    tauH τ x (m - n) = tauH τ x m - tauH τ x n := by
  unfold tauH
  rw [Matrix.map_sub τ (map_sub τ), mul_sub, sub_mul]

theorem tauH_one (τ : E →+* E) {x : E} (hx : x ≠ 0) : tauH τ x 1 = 1 := by
  unfold tauH
  rw [Matrix.map_one τ (map_zero τ) (map_one τ), mul_one, PM_mul_PI hx]

theorem tauH_inv (τ : E →+* E) {x : E} (hx : x ≠ 0) {m mi : Matrix (Fin 3) (Fin 3) E}
    (h1 : m * mi = 1) (h2 : mi * m = 1) (hm : tauH τ x m = m) : tauH τ x mi = mi := by
  calc tauH τ x mi = (mi * m) * tauH τ x mi := by rw [h2, one_mul]
    _ = mi * (tauH τ x m * tauH τ x mi) := by rw [hm, mul_assoc]
    _ = mi := by rw [← tauH_mul τ hx, h1, tauH_one τ hx, mul_one]

theorem trace_tauH (τ : E →+* E) {x : E} (hx : x ≠ 0) (m : Matrix (Fin 3) (Fin 3) E) :
    (tauH τ x m).trace = τ m.trace := by
  unfold tauH
  rw [Matrix.trace_mul_cycle, PI_mul_PM hx, one_mul]
  simp [Matrix.trace_fin_three]

theorem tauH_eq (τ : E →+* E) {x : E} (hx : x ≠ 0) (m : Matrix (Fin 3) (Fin 3) E) :
    tauH τ x m = !![τ (m 0 0), τ (m 0 2) * x⁻¹, τ (m 0 1) * x⁻¹;
      x * τ (m 2 0), τ (m 2 2), τ (m 2 1);
      x * τ (m 1 0), τ (m 1 2), τ (m 1 1)] := by
  ext i j
  rw [tauH]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [PM, PI] <;> field_simp

theorem tauH_iota (σ τ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a)
    (hστ : ∀ a, σ (τ a) = τ (σ (σ a))) {x : E} (hx : x ≠ 0) (a : E) :
    tauH τ x (iota σ a) = iota σ (τ a) := by
  rw [tauH_eq τ hx]
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota_apply, hστ, hσ3]

theorem tauH_PiM (τ : E →+* E) {x : E} (hx : x ≠ 0) (hτx : τ x = x⁻¹) :
    tauH τ x (PiM x) = PiI x := by
  rw [tauH_eq τ hx]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiM, PiI, hτx, hx]

theorem tauH_PiI (τ : E →+* E) {x : E} (hx : x ≠ 0) (hτx : τ x = x⁻¹) :
    tauH τ x (PiI x) = PiM x := by
  rw [tauH_eq τ hx]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PiM, PiI, hτx, hx]

def theta (σ : E →+* E) (x c : E) : Matrix (Fin 3) (Fin 3) E := iota σ c * (PiM x + PiI x)

def delta (σ : E →+* E) (x c d : E) : Matrix (Fin 3) (Fin 3) E :=
  iota σ d * theta σ x c - theta σ x c * iota σ d

theorem theta_eq (σ : E →+* E) (x c : E) :
    theta σ x c = !![0, c, c * x⁻¹; σ c, 0, σ c; σ (σ c) * x, σ (σ c), 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [theta, iota_apply, PiM, PiI, Matrix.mul_apply, Fin.sum_univ_three]

theorem delta_eq (σ : E →+* E) (x c d : E) :
    delta σ x c d = !![0, c * (d - σ d), c * x⁻¹ * (d - σ (σ d));
      σ c * (σ d - d), 0, σ c * (σ d - σ (σ d));
      σ (σ c) * x * (σ (σ d) - d), σ (σ c) * (σ (σ d) - σ d), 0] := by
  rw [delta, theta_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [iota_apply] <;> ring

theorem cube_aux (c0 c1 c2 : E) {x : E} (hx : x ≠ 0) :
    (!![0, c0, c0 * x⁻¹; c1, 0, c1; c2 * x, c2, 0] : Matrix (Fin 3) (Fin 3) E) *
        !![0, c0, c0 * x⁻¹; c1, 0, c1; c2 * x, c2, 0] *
        !![0, c0, c0 * x⁻¹; c1, 0, c1; c2 * x, c2, 0] =
      (c0 * c1 * c2 * (x + x⁻¹)) • (1 : Matrix (Fin 3) (Fin 3) E) +
        (c0 * c1 + c1 * c2 + c2 * c0) • !![0, c0, c0 * x⁻¹; c1, 0, c1; c2 * x, c2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem theta_cube (σ : E →+* E) {x : E} (hx : x ≠ 0) (c : E)
    (hc : c * σ c + σ c * σ (σ c) + σ (σ c) * c = 0) :
    theta σ x c * theta σ x c * theta σ x c =
      (c * σ c * σ (σ c) * (x + x⁻¹)) • (1 : Matrix (Fin 3) (Fin 3) E) := by
  rw [theta_eq, cube_aux c (σ c) (σ (σ c)) hx, hc, zero_smul, add_zero]

theorem theta_InA (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hx : x ≠ 0)
    (hσx : σ x = x) (c : E) : InA σ x (theta σ x c) :=
  (InA.iota σ hσ3 x c).mul ((InA.PiM σ hσx).add (InA.PiI σ hx hσx))

theorem delta_InA (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hx : x ≠ 0)
    (hσx : σ x = x) (c d : E) : InA σ x (delta σ x c d) :=
  ((InA.iota σ hσ3 x d).mul (theta_InA σ hσ3 hx hσx c)).sub
    ((theta_InA σ hσ3 hx hσx c).mul (InA.iota σ hσ3 x d))

theorem tauH_theta (σ τ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a)
    (hστ : ∀ a, σ (τ a) = τ (σ (σ a))) {x : E} (hx : x ≠ 0) (hτx : τ x = x⁻¹) {c : E}
    (hτc : τ c = c) : tauH τ x (theta σ x c) = theta σ x c := by
  rw [theta, tauH_mul τ hx, tauH_add, tauH_iota σ τ hσ3 hστ hx, tauH_PiM τ hx hτx,
    tauH_PiI τ hx hτx, hτc, add_comm]

theorem tauH_delta (σ τ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a)
    (hστ : ∀ a, σ (τ a) = τ (σ (σ a))) {x : E} (hx : x ≠ 0) (hτx : τ x = x⁻¹) {c d : E}
    (hτc : τ c = c) (hτd : τ d = d) : tauH τ x (delta σ x c d) = delta σ x c d := by
  rw [delta, tauH_sub, tauH_mul τ hx, tauH_mul τ hx, tauH_iota σ τ hσ3 hστ hx,
    tauH_theta σ τ hσ3 hστ hx hτx hτc, hτd]

/-- Entries of `θδ` and `δθ` used to show that `ζ` is not scalar. -/
theorem td_entries (σ : E →+* E) (x c d : E) :
    (theta σ x c * delta σ x c d) 0 1 = c * x⁻¹ * σ (σ c) * (σ (σ d) - σ d) ∧
    (delta σ x c d * theta σ x c) 0 1 = c * x⁻¹ * σ (σ c) * (d - σ (σ d)) ∧
    (theta σ x c * delta σ x c d) 0 2 = c * σ c * (σ d - σ (σ d)) ∧
    (delta σ x c d * theta σ x c) 0 2 = c * σ c * (d - σ d) := by
  rw [theta_eq, delta_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem matrix_main (σ τ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a)
    (hστ : ∀ a, σ (τ a) = τ (σ (σ a))) {x : E} (hx : x ≠ 0) (hσx : σ x = x) (hτx : τ x = x⁻¹)
    (hN : ¬ ∃ y : E, y * σ y * σ (σ y) = x)
    {c : E} (hc0 : c ≠ 0) (hτc : τ c = c) (hc : c * σ c + σ c * σ (σ c) + σ (σ c) * c = 0)
    {d : E} (hτd : τ d = d) (hd : σ d + σ (σ d) ≠ 2 * d) :
    ∃ (ζ : Matrix (Fin 3) (Fin 3) E) (t : E), σ t = t ∧ τ t = t ∧ InA σ x ζ ∧
      ζ * ζ * ζ - t • (ζ * ζ) - (t + 3) • ζ - 1 = 0 ∧
      ∀ z : E, ζ ≠ z • (1 : Matrix (Fin 3) (Fin 3) E) := by
  have hσc : σ c ≠ 0 := fun h => hc0 ((map_eq_zero σ).1 h)
  have hσσc : σ (σ c) ≠ 0 := fun h => hσc ((map_eq_zero σ).1 h)
  have hθA := theta_InA σ hσ3 hx hσx c
  have hδA := delta_InA σ hσ3 hx hσx c d
  have hθ0 : theta σ x c ≠ 0 := by
    intro h
    have e := congrFun (congrFun h 0) 1
    rw [theta_eq] at e
    exact hc0 (by simpa using e)
  have hdd : d - σ d ≠ 0 := by
    intro h
    have h' : σ d = d := (sub_eq_zero.1 h).symm
    exact hd (by rw [h', h']; ring)
  have hδ0 : delta σ x c d ≠ 0 := by
    intro h
    have e := congrFun (congrFun h 0) 1
    rw [delta_eq] at e
    have e' : c * (d - σ d) = 0 := by simpa using e
    exact (mul_ne_zero hc0 hdd) e'
  obtain ⟨hθ1, hθ2, hθiA⟩ := hθA.inv_mem hσ3 hσx hN hθ0
  obtain ⟨hδ1, hδ2, hδiA⟩ := hδA.inv_mem hσ3 hσx hN hδ0
  have hcomm : theta σ x c * theta σ x c * theta σ x c * iota σ d =
      iota σ d * (theta σ x c * theta σ x c * theta σ x c) := by
    rw [theta_cube σ hx c hc, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  obtain ⟨hrel, hinv⟩ := shanks_rel (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d)
    (delta σ x c d)⁻¹ (iota σ d) hθ1 hθ2 hδ1 hδ2 hcomm rfl
  have hτθ := tauH_theta σ τ hσ3 hστ hx hτx hτc
  have hτδ := tauH_delta σ τ hσ3 hστ hx hτx hτc hτd
  have hτθi := tauH_inv τ hx hθ1 hθ2 hτθ
  have hτδi := tauH_inv τ hx hδ1 hδ2 hτδ
  have hζA : InA σ x (zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹) := hθA.mul ((hδA.mul hθiA).mul hδiA)
  have hζτ : tauH τ x (zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹) = zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹ := by
    rw [zetaM, tauH_mul τ hx, tauH_mul τ hx, tauH_mul τ hx, hτθ, hτδ, hτθi, hτδi]
  refine ⟨zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹, (zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹).trace, hζA.trace_fixed hx, ?_, hζA, hrel, ?_⟩
  · rw [← trace_tauH τ hx, hζτ]
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [hz, h0, zero_smul, zero_mul] at hinv
      exact zero_ne_one hinv
    have c1 : ∀ r : Matrix (Fin 3) (Fin 3) E, (delta σ x c d)⁻¹ * ((delta σ x c d) * r) = r := fun r => by
      rw [← mul_assoc, hδ2, one_mul]
    have h6 : (theta σ x c) * (delta σ x c d) = z • ((delta σ x c d) * (theta σ x c)) := by
      have e : (theta σ x c) * (delta σ x c d) = zetaM (theta σ x c) (theta σ x c)⁻¹ (delta σ x c d) (delta σ x c d)⁻¹ * ((delta σ x c d) * (theta σ x c)) := by
        rw [zetaM]; simp only [mul_assoc, c1, hθ2, mul_one]
      rw [e, hz, Matrix.smul_mul, one_mul]
    obtain ⟨t1, t2, t3, t4⟩ := td_entries σ x c d
    have e1 := congrFun (congrFun h6 0) 1
    have e2 := congrFun (congrFun h6 0) 2
    rw [Matrix.smul_apply, smul_eq_mul, t1, t2] at e1
    rw [Matrix.smul_apply, smul_eq_mul, t3, t4] at e2
    have hk1 : c * x⁻¹ * σ (σ c) ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero hx)) hσσc
    have hk2 : c * σ c ≠ 0 := mul_ne_zero hc0 hσc
    have f1 : σ (σ d) - σ d = z * (d - σ (σ d)) := by
      apply mul_left_cancel₀ hk1
      linear_combination e1
    have f2 : σ d - σ (σ d) = z * (d - σ d) := by
      apply mul_left_cancel₀ hk2
      linear_combination e2
    have f3 : z * (2 * d - σ d - σ (σ d)) = 0 := by
      linear_combination (-1 : E) * f1 - f2
    have f4 : 2 * d - σ d - σ (σ d) = 0 := (mul_eq_zero.1 f3).resolve_left hz0
    exact hd (by linear_combination (-1 : E) * f4)

end Desc

end OMA.P298362

namespace OMA.P298362

open Polynomial

section PartB

/-! ### The map `R(z) = −1/(z+1)` and the roots of `Z³ − aZ² − (a+3)Z − 1` -/

section Field

variable {L : Type} [Field L]

/-- `R(z) = −1/(z+1)`. -/
noncomputable def B_Rf (z : L) : L := -(z + 1)⁻¹

/-- `z` is a root of `Z³ − aZ² − (a+3)Z − 1`. -/
def B_Sh (a z : L) : Prop := z ^ 3 - a * z ^ 2 - (a + 3) * z - 1 = 0

theorem B_Sh_ne_zero {a z : L} (h : B_Sh a z) : z ≠ 0 := by
  rintro rfl
  unfold B_Sh at h
  simp at h

theorem B_Sh_add_one_ne_zero {a z : L} (h : B_Sh a z) : z + 1 ≠ 0 := by
  intro hz
  unfold B_Sh at h
  have h1 : (1 : L) = 0 := by
    linear_combination h - (z ^ 2 - (a + 1) * z - 2) * hz
  exact one_ne_zero h1

theorem B_Rf_mul {z : L} (hz : z + 1 ≠ 0) : B_Rf z * (z + 1) = -1 := by
  rw [B_Rf, neg_mul, inv_mul_cancel₀ hz]

theorem B_Sh_Rf {a z : L} (h : B_Sh a z) : B_Sh a (B_Rf z) := by
  have hw := B_Rf_mul (B_Sh_add_one_ne_zero h)
  have hz3 : (z + 1) ^ 3 ≠ 0 := pow_ne_zero _ (B_Sh_add_one_ne_zero h)
  unfold B_Sh at h ⊢
  generalize B_Rf z = w at hw ⊢
  have key : (w ^ 3 - a * w ^ 2 - (a + 3) * w - 1) * (z + 1) ^ 3 = 0 := by
    linear_combination ((w * (z + 1)) ^ 2 - w * (z + 1) + 1 - a * (z + 1) * (w * (z + 1) - 1)
      - (a + 3) * (z + 1) ^ 2) * hw - h
  exact (mul_eq_zero.1 key).resolve_right hz3

theorem B_Rf_three {a z : L} (h : B_Sh a z) : B_Rf (B_Rf (B_Rf z)) = z := by
  have h0 := B_Sh_ne_zero h
  have h1 := B_Sh_add_one_ne_zero h
  have hS1 := B_Sh_Rf h
  have hS2 := B_Sh_Rf hS1
  have e1 := B_Rf_mul h1
  have e2 := B_Rf_mul (B_Sh_add_one_ne_zero hS1)
  have e3 := B_Rf_mul (B_Sh_add_one_ne_zero hS2)
  have ha := B_Sh_ne_zero hS1
  have hb1 := B_Sh_add_one_ne_zero hS2
  generalize B_Rf (B_Rf (B_Rf z)) = c at e3 ⊢
  generalize B_Rf (B_Rf z) = b at e2 e3 hb1
  generalize B_Rf z = w at e1 e2 ha
  -- `w (z+1) = −1`, `b (w+1) = −1`, `c (b+1) = −1`
  have hz : z * (b + 1) = -1 := by
    have : w * (z * (b + 1) + 1) = 0 := by
      linear_combination (b + 1) * e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha
    · linear_combination h
  have : (c - z) * (b + 1) = 0 := by linear_combination e3 - hz
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hb1

theorem B_Sh_iter {a r : L} (h : B_Sh a r) (n : ℕ) : B_Sh a (B_Rf^[n] r) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact B_Sh_Rf ih

theorem B_iter_three {a r : L} (h : B_Sh a r) : B_Rf^[3] r = r :=
  B_Rf_three h

theorem B_iter_mod {a r : L} (h : B_Sh a r) (n : ℕ) : B_Rf^[n % 3] r = B_Rf^[n] r := by
  conv_rhs => rw [← Nat.mod_add_div n 3]
  rw [Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed (B_iter_three h)]

theorem B_iter_add {a r : L} (h : B_Sh a r) (j j' : ZMod 3) :
    B_Rf^[(j + j').val] r = B_Rf^[j'.val] (B_Rf^[j.val] r) := by
  rw [ZMod.val_add, B_iter_mod h, add_comm, Function.iterate_add_apply]

theorem B_iter_inj {a r : L} (h : B_Sh a r) (hr : r ^ 2 + r + 1 ≠ 0) {j j' : ZMod 3}
    (hjj : B_Rf^[j.val] r = B_Rf^[j'.val] r) : j = j' := by
  by_contra hne
  have hzS : B_Sh a (B_Rf^[j.val] r) := B_Sh_iter h _
  have hd : B_Rf^[(j' - j).val] (B_Rf^[j.val] r) = B_Rf^[j.val] r := by
    rw [← B_iter_add h, add_sub_cancel]; exact hjj.symm
  have hdv : (j' - j).val = 1 ∨ (j' - j).val = 2 := by
    have h1 : (j' - j).val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero]
      exact sub_ne_zero.2 (Ne.symm hne)
    have h2 : (j' - j).val < 3 := ZMod.val_lt _
    omega
  have hfix : B_Rf (B_Rf^[j.val] r) = B_Rf^[j.val] r := by
    rcases hdv with h1 | h2
    · rw [h1] at hd; exact hd
    · rw [h2] at hd
      have h3 : B_Rf (B_Rf (B_Rf (B_Rf^[j.val] r))) = B_Rf^[j.val] r := B_Rf_three hzS
      have hd' : B_Rf (B_Rf (B_Rf^[j.val] r)) = B_Rf^[j.val] r := hd
      rw [hd'] at h3
      exact h3
  have hrz : r = B_Rf^[j.val] r := by
    have h4 := B_iter_add h j (-j)
    rw [add_neg_cancel, ZMod.val_zero, Function.iterate_zero, id] at h4
    exact h4.trans (Function.iterate_fixed hfix _)
  rw [← hrz] at hfix
  apply hr
  have h5 := B_Rf_mul (B_Sh_add_one_ne_zero h)
  rw [hfix] at h5
  linear_combination h5

theorem B_map_Rf {L' : Type} [Field L'] (φ : L →+* L') (z : L) : φ (B_Rf z) = B_Rf (φ z) := by
  simp [B_Rf, map_neg, map_inv₀, map_add, map_one]

theorem B_map_iter {L' : Type} [Field L'] (φ : L →+* L') (n : ℕ) (z : L) :
    φ (B_Rf^[n] z) = B_Rf^[n] (φ z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', B_map_Rf, ih]

end Field

/-! ### The polynomial -/

section Poly

variable {K : Type} [Field K]

theorem B_shanks_natDegree (t : K) : (shanks t).natDegree = 3 := by
  unfold shanks
  compute_degree!

theorem B_shanks_monic (t : K) : (shanks t).Monic := by
  unfold shanks
  monicity!

theorem B_eval₂_shanks {L : Type} [CommRing L] (f : K →+* L) (t : K) (z : L) :
    (shanks t).eval₂ f z = z ^ 3 - f t * z ^ 2 - (f t + 3) * z - 1 := by
  have h3 : f 3 = 3 := map_ofNat f 3
  simp [shanks, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, h3]

end Poly

/-! ### The field `L = E[Z]/(g_t)` and its automorphisms -/

section Ext

variable {K E : Type} [Field K] [Field E] [Algebra K E]

variable (E) in
/-- `g_t` over `E`. -/
noncomputable abbrev B_gE (t : K) : E[X] := (shanks t).map (algebraMap K E)

variable (E) in
/-- `L = E[Z]/(g_t)`. -/
abbrev B_L (t : K) : Type := AdjoinRoot (B_gE E t)

theorem B_gE_monic (t : K) : (B_gE E t).Monic := (B_shanks_monic t).map _

theorem B_gE_natDegree (t : K) : (B_gE E t).natDegree = 3 := by
  rw [B_gE, (B_shanks_monic t).natDegree_map, B_shanks_natDegree]

instance B_finE (t : K) : FiniteDimensional E (B_L E t) := (B_gE_monic t).finite_adjoinRoot

theorem B_finrank (t : K) : Module.finrank E (B_L E t) = 3 := by
  rw [(AdjoinRoot.powerBasis (B_gE_monic t).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    B_gE_natDegree]

instance B_finK (t : K) [FiniteDimensional K E] : FiniteDimensional K (B_L E t) :=
  Module.Finite.trans E (B_L E t)

theorem B_card_gal (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) : Nat.card (E ≃ₐ[K] E) = 6 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm]
  simp [Nat.factorial]

theorem B_card_src (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) :
    Nat.card (Multiplicative (ZMod 3) × (E ≃ₐ[K] E)) = 18 := by
  rw [Nat.card_prod, B_card_gal e, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

variable (t : K) [hF : Fact (Irreducible (B_gE E t))]

/-- The adjoined root. -/
noncomputable abbrev B_r : B_L E t := AdjoinRoot.root (B_gE E t)

/-- The parameter `t` in `L`. -/
noncomputable abbrev B_tL : B_L E t := AdjoinRoot.of (B_gE E t) (algebraMap K E t)

theorem B_Sh_root : B_Sh (B_tL (E := E) t) (B_r (E := E) t) := by
  have h : (shanks t).eval₂ ((AdjoinRoot.of (B_gE E t)).comp (algebraMap K E)) (B_r t) = 0 := by
    rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _
  rw [B_eval₂_shanks] at h
  exact h

theorem B_root_quad : (B_r (E := E) t) ^ 2 + B_r t + 1 ≠ 0 := by
  have hq : (X ^ 2 + X + 1 : E[X]) ≠ 0 := by
    intro h
    have h2 := congrArg (fun p : E[X] => p.coeff 2) h
    simp [coeff_X, coeff_one] at h2
  have hlt : (X ^ 2 + X + 1 : E[X]).natDegree < (B_gE E t).natDegree := by
    rw [B_gE_natDegree]
    exact lt_of_le_of_lt (by compute_degree) (by norm_num)
  have h3 := AdjoinRoot.mk_ne_zero_of_natDegree_lt (B_gE_monic t) hq hlt
  simpa using h3

/-- The three roots of `g_t` in `L`. -/
noncomputable def B_rho (j : ZMod 3) : B_L E t := B_Rf^[j.val] (B_r t)

theorem B_rho_zero : B_rho (E := E) t 0 = B_r t := by
  simp [B_rho]

theorem B_rho_Sh (j : ZMod 3) : B_Sh (B_tL (E := E) t) (B_rho t j) :=
  B_Sh_iter (B_Sh_root t) _

theorem B_rho_add (j j' : ZMod 3) : B_rho (E := E) t (j + j') = B_Rf^[j'.val] (B_rho t j) :=
  B_iter_add (B_Sh_root t) j j'

theorem B_rho_inj : Function.Injective (B_rho (E := E) t) :=
  fun _ _ h => B_iter_inj (B_Sh_root t) (B_root_quad t) h

theorem B_lift_cond (j : ZMod 3) (h : E ≃ₐ[K] E) :
    (B_gE E t).eval₂ ((AdjoinRoot.of (B_gE E t)).comp (h : E →+* E)) (B_rho t j) = 0 := by
  rw [eval₂_map, B_eval₂_shanks]
  have h1 := B_rho_Sh (E := E) t j
  simpa [B_Sh, B_tL] using h1

/-- The ring endomorphism of `L` acting by `h` on `E` and sending the root to `ρ j`. -/
noncomputable def B_phiR (j : ZMod 3) (h : E ≃ₐ[K] E) : B_L E t →+* B_L E t :=
  AdjoinRoot.lift ((AdjoinRoot.of (B_gE E t)).comp (h : E →+* E)) (B_rho t j) (B_lift_cond t j h)

theorem B_phiR_of (j : ZMod 3) (h : E ≃ₐ[K] E) (a : E) :
    B_phiR t j h (AdjoinRoot.of (B_gE E t) a) = AdjoinRoot.of (B_gE E t) (h a) := by
  rw [B_phiR, AdjoinRoot.lift_of]; rfl

theorem B_phiR_root (j : ZMod 3) (h : E ≃ₐ[K] E) : B_phiR t j h (B_r t) = B_rho t j := by
  rw [B_phiR, AdjoinRoot.lift_root]

theorem B_phiR_rho (j j' : ZMod 3) (h : E ≃ₐ[K] E) :
    B_phiR t j h (B_rho t j') = B_rho t (j + j') := by
  rw [B_rho_add]
  show B_phiR t j h (B_Rf^[j'.val] (B_r (E := E) t)) = _
  rw [B_map_iter, B_phiR_root]

theorem B_phiR_mk_zero (h : E ≃ₐ[K] E) (p : E[X]) :
    B_phiR t 0 h (AdjoinRoot.mk (B_gE E t) p) = AdjoinRoot.mk (B_gE E t) (p.map (h : E →+* E)) := by
  rw [B_phiR, AdjoinRoot.lift_mk, B_rho_zero, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
    AdjoinRoot.aeval_eq]

/-- The same map as a `K`-algebra endomorphism. -/
noncomputable def B_phi (j : ZMod 3) (h : E ≃ₐ[K] E) : B_L E t →ₐ[K] B_L E t :=
  { B_phiR t j h with
    commutes' := fun k => by
      show B_phiR t j h (algebraMap K (B_L E t) k) = algebraMap K (B_L E t) k
      rw [IsScalarTower.algebraMap_apply K E (B_L E t), AdjoinRoot.algebraMap_eq, B_phiR_of,
        AlgEquiv.commutes] }

theorem B_phi_apply (j : ZMod 3) (h : E ≃ₐ[K] E) (z : B_L E t) : B_phi t j h z = B_phiR t j h z :=
  rfl

theorem B_phi_comp (j j' : ZMod 3) (h h' : E ≃ₐ[K] E) :
    (B_phi t j h).comp (B_phi t j' h') = B_phi t (j + j') (h * h') := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · ext a
    show B_phiR t j h (B_phiR t j' h' (AdjoinRoot.of _ a))
      = B_phiR t (j + j') (h * h') (AdjoinRoot.of _ a)
    rw [B_phiR_of, B_phiR_of, B_phiR_of]; rfl
  · show B_phiR t j h (B_phiR t j' h' (B_r t)) = B_phiR t (j + j') (h * h') (B_r t)
    rw [B_phiR_root, B_phiR_root, B_phiR_rho]

/-- The action of `Z/3 × Gal(E/K)` on `L`, as endomorphisms. -/
noncomputable def B_Phi : Multiplicative (ZMod 3) × (E ≃ₐ[K] E) →* (B_L E t →ₐ[K] B_L E t) where
  toFun a := B_phi t a.1.toAdd a.2
  map_one' := by
    apply AlgHom.coe_ringHom_injective
    apply AdjoinRoot.ringHom_ext
    · ext a
      show B_phiR t (0 : ZMod 3) 1 (AdjoinRoot.of _ a) = AdjoinRoot.of _ a
      rw [B_phiR_of]; rfl
    · show B_phiR t (0 : ZMod 3) 1 (B_r t) = B_r t
      rw [B_phiR_root, B_rho_zero]
  map_mul' a b := (B_phi_comp t _ _ _ _).symm

variable [FiniteDimensional K E]

/-- The action of `Z/3 × Gal(E/K)` on `L`, as automorphisms. -/
noncomputable def B_Psi : Multiplicative (ZMod 3) × (E ≃ₐ[K] E) →* (B_L E t ≃ₐ[K] B_L E t) :=
  (algEquivEquivAlgHom K (B_L E t)).symm.toMonoidHom.comp (B_Phi t)

theorem B_Psi_apply (a : Multiplicative (ZMod 3) × (E ≃ₐ[K] E)) (z : B_L E t) :
    B_Psi t a z = B_phiR t a.1.toAdd a.2 z :=
  rfl

theorem B_Psi_inj : Function.Injective (B_Psi (E := E) t) := by
  intro a b hab
  have h1 : ∀ z, B_phiR t a.1.toAdd a.2 z = B_phiR t b.1.toAdd b.2 z := fun z => by
    rw [← B_Psi_apply, ← B_Psi_apply, hab]
  have h2 : a.2 = b.2 := by
    ext z
    have h3 := h1 (AdjoinRoot.of _ z)
    rw [B_phiR_of, B_phiR_of] at h3
    exact (AdjoinRoot.of (B_gE E t)).injective h3
  have h3 : a.1.toAdd = b.1.toAdd := by
    apply B_rho_inj (E := E) t
    have h4 := h1 (B_r (E := E) t)
    rwa [B_phiR_root, B_phiR_root] at h4
  exact Prod.ext (Multiplicative.toAdd.injective h3) h2

variable [IsGalois K E] (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3))

include e in
theorem B_finrank_KL : Module.finrank K (B_L E t) = 18 := by
  rw [← Module.finrank_mul_finrank K E (B_L E t), ← IsGalois.card_aut_eq_finrank K E,
    B_card_gal e, B_finrank t]

include e in
theorem B_card_aut : Nat.card (B_L E t ≃ₐ[K] B_L E t) = 18 := by
  apply le_antisymm
  · have h1 := AlgEquiv.card_le (F := K) (K := B_L E t)
    rw [← Nat.card_eq_fintype_card, B_finrank_KL t e] at h1
    exact h1
  · rw [← B_card_src e]
    exact Nat.card_le_card_of_injective _ (B_Psi_inj t)

include e in
theorem B_Psi_bij : Function.Bijective (B_Psi (E := E) t) :=
  (Nat.bijective_iff_injective_and_card _).2
    ⟨B_Psi_inj t, by rw [B_card_src e, B_card_aut t e]⟩

end Ext

/-- Part B: from the interface to the structure. -/
theorem partB {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s₁ s₂ : E ≃ₐ[K] E) (x : E) (t : K) (y : E[X])
    (hirr : Irreducible ((shanks t).map (algebraMap K E)))
    (hdvd : (shanks t).map (algebraMap K E) ∣
        y * y.map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) *
          (y.map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E)).map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) -
        C x) :
    Nonempty (OMA.S_mo_298362.SplitCubicGaloisExt K E e s₁ s₂ x) := by
  have : Fact (Irreducible (B_gE E t)) := ⟨hirr⟩
  have hbij := B_Psi_bij t e
  let G : Multiplicative (ZMod 3) × (E ≃ₐ[K] E) ≃* (B_L E t ≃ₐ[K] B_L E t) :=
    MulEquiv.ofBijective (B_Psi t) hbij
  have hG : ∀ a z, G a z = B_phiR t a.1.toAdd a.2 z := fun a z => rfl
  refine ⟨{ L := B_L E t
            isGalois := IsGalois.of_card_aut_eq_finrank K (B_L E t)
              (by rw [B_card_aut t e, B_finrank_KL t e])
            finrank_eq := B_finrank t
            galIso := G.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)
            galIso_restrict := ?_
            y := AdjoinRoot.mk (B_gE E t) y
            norm_eq := ?_ }⟩
  · intro τ z
    obtain ⟨a, rfl⟩ := G.surjective τ
    have h1 : (G.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)) (G a) = (a.1, e a.2) := by
      rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      rfl
    rw [h1]
    simp only [MulEquiv.symm_apply_apply]
    show G a (AdjoinRoot.of _ z) = AdjoinRoot.of _ (a.2 z)
    rw [hG, B_phiR_of]
  · intro σL
    have hσ : σL = G (1, s₁ * s₂) := by
      show (G.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)).symm (1, e (s₁ * s₂))
        = G (1, s₁ * s₂)
      rw [MulEquiv.symm_apply_eq, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      rfl
    have hmk : ∀ p : E[X], σL (AdjoinRoot.mk (B_gE E t) p)
        = AdjoinRoot.mk (B_gE E t) (p.map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E)) := by
      intro p
      rw [hσ, hG]
      exact B_phiR_mk_zero t _ p
    rw [hmk, hmk, ← map_mul, ← map_mul]
    rw [show algebraMap E (B_L E t) x = AdjoinRoot.mk (B_gE E t) (C x) from rfl,
      AdjoinRoot.mk_eq_mk]
    exact hdvd

end PartB

end OMA.P298362

namespace OMA.P298362

open Polynomial

open Matrix

section NoRoot

variable {E : Type} [Field E]

theorem iota_fixed (σ : E →+* E) {a : E} (h : σ a = a) :
    iota σ a = a • (1 : Matrix (Fin 3) (Fin 3) E) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota_apply, h]

theorem InA.smul {σ : E →+* E} {x : E} {a : E} (ha : σ a = a) {m : Matrix (Fin 3) (Fin 3) E}
    (hm : InA σ x m) : InA σ x (a • m) := by
  unfold InA at *
  have e : (a • m).map σ = a • m.map σ := by
    ext i j
    simp [ha]
  rw [Matrix.mul_smul, hm, e, Matrix.smul_mul]

/-- An involution fixing `t` fixes every root of `Z³ − tZ² − (t+3)Z − 1`. -/
theorem inv_fix_root (s : E →+* E) (hs2 : ∀ a, s (s a) = a) {t : E} (hst : s t = t) {z : E}
    (hz : z ^ 3 - t * z ^ 2 - (t + 3) * z - 1 = 0) : s z = z := by
  have hsz : (s z) ^ 3 - t * (s z) ^ 2 - (t + 3) * (s z) - 1 = 0 := by
    have h := congrArg s hz
    have h3 : s 3 = 3 := map_ofNat s 3
    simpa only [map_sub, map_mul, map_pow, map_add, hst, h3, map_one, map_zero] using h
  have hfac : z * (z + 1) * ((s z) ^ 3 - t * (s z) ^ 2 - (t + 3) * (s z) - 1) =
      (s z - z) * ((z + 1) * s z + 1) * (z * s z + z + 1) +
        ((s z) ^ 2 + s z) * (z ^ 3 - t * z ^ 2 - (t + 3) * z - 1) := by ring
  rw [hsz, hz, mul_zero, mul_zero, add_zero] at hfac
  rcases mul_eq_zero.1 hfac.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · have h' := congrArg s h
      simp only [map_add, map_mul, map_one, hs2, map_zero] at h'
      linear_combination h - h'
  · have h' := congrArg s h
    simp only [map_add, map_mul, map_one, hs2, map_zero] at h'
    linear_combination h' - h

theorem no_root (σ τ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) (hτ2 : ∀ a, τ (τ a) = a)
    (hστ : ∀ a, σ (τ a) = τ (σ (σ a))) {x : E} (hσx : σ x = x)
    (hN : ¬ ∃ y : E, y * σ y * σ (σ y) = x)
    {ζ : Matrix (Fin 3) (Fin 3) E} {t : E} (hσt : σ t = t) (hτt : τ t = t) (hζA : InA σ x ζ)
    (hrel : ζ * ζ * ζ - t • (ζ * ζ) - (t + 3) • ζ - 1 = 0)
    (hns : ∀ z : E, ζ ≠ z • (1 : Matrix (Fin 3) (Fin 3) E)) (z : E) :
    z ^ 3 - t * z ^ 2 - (t + 3) * z - 1 ≠ 0 := by
  intro hz
  have h1 : τ z = z := inv_fix_root τ hτ2 hτt hz
  have h2 : (τ.comp σ) z = z := inv_fix_root (τ.comp σ)
    (fun a => by simp only [RingHom.comp_apply]; rw [hστ, hτ2, hσ3])
    (by simp only [RingHom.comp_apply]; rw [hσt, hτt]) hz
  have hσz : σ z = z := by
    have h2' : τ (σ z) = z := h2
    calc σ z = τ (τ (σ z)) := (hτ2 _).symm
      _ = τ z := by rw [h2']
      _ = z := h1
  have hσz1 : σ (z + 1) = z + 1 := by rw [map_add, hσz, map_one]
  have hfac : (z * (z + 1)) • (ζ * ζ * ζ - t • (ζ * ζ) - (t + 3) • ζ - 1) =
      (ζ - z • (1 : Matrix (Fin 3) (Fin 3) E)) * ((z + 1) • ζ + 1) *
          (z • ζ + (z + 1) • (1 : Matrix (Fin 3) (Fin 3) E)) +
        (z ^ 3 - t * z ^ 2 - (t + 3) * z - 1) • (ζ * ζ + ζ) := by
    simp only [sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_sub, smul_add, smul_smul, mul_assoc]
    module
  rw [hrel, hz, smul_zero, zero_smul, add_zero] at hfac
  have hA1 : InA σ x (ζ - z • (1 : Matrix (Fin 3) (Fin 3) E)) :=
    hζA.sub (InA.smul hσz (InA.one σ x))
  have hA2 : InA σ x ((z + 1) • ζ + 1) := (InA.smul hσz1 hζA).add (InA.one σ x)
  have hA3 : InA σ x (z • ζ + (z + 1) • (1 : Matrix (Fin 3) (Fin 3) E)) :=
    (InA.smul hσz hζA).add (InA.smul hσz1 (InA.one σ x))
  by_cases f1 : ζ - z • (1 : Matrix (Fin 3) (Fin 3) E) = 0
  · exact hns z (sub_eq_zero.1 f1)
  by_cases f2 : (z + 1) • ζ + 1 = 0
  · by_cases hz1 : z + 1 = 0
    · rw [hz1, zero_smul, zero_add] at f2
      exact one_ne_zero f2
    · have h' : (z + 1) • ζ = -1 := eq_neg_of_add_eq_zero_left f2
      apply hns (-(z + 1)⁻¹)
      calc ζ = (z + 1)⁻¹ • ((z + 1) • ζ) := by rw [smul_smul, inv_mul_cancel₀ hz1, one_smul]
        _ = (-(z + 1)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) E) := by rw [h', smul_neg, neg_smul]
  by_cases f3 : z • ζ + (z + 1) • (1 : Matrix (Fin 3) (Fin 3) E) = 0
  · by_cases hz0 : z = 0
    · rw [hz0, zero_smul, zero_add, zero_add, one_smul] at f3
      exact one_ne_zero f3
    · have h' : z • ζ = -((z + 1) • (1 : Matrix (Fin 3) (Fin 3) E)) :=
        eq_neg_of_add_eq_zero_left f3
      apply hns (-(z⁻¹ * (z + 1)))
      calc ζ = z⁻¹ • (z • ζ) := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
        _ = (-(z⁻¹ * (z + 1))) • (1 : Matrix (Fin 3) (Fin 3) E) := by
          rw [h', smul_neg, smul_smul, neg_smul]
  have d1 := hA1.det_ne_zero hσ3 hσx hN f1
  have d2 := hA2.det_ne_zero hσ3 hσx hN f2
  have d3 := hA3.det_ne_zero hσ3 hσx hN f3
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_zero] at hdet
  exact mul_ne_zero (mul_ne_zero d1 d2) d3 hdet.symm

end NoRoot

section Psi

variable {E : Type} [Field E]

theorem psi_mul_X_pow (ι : E →+* Matrix (Fin 3) (Fin 3) E) (ζ : Matrix (Fin 3) (Fin 3) E)
    (p : E[X]) (n : ℕ) : (p * X ^ n).eval₂ ι ζ = p.eval₂ ι ζ * ζ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, eval₂_mul_X, ih, pow_succ, mul_assoc]

theorem psi_ideal (ι : E →+* Matrix (Fin 3) (Fin 3) E) (ζ : Matrix (Fin 3) (Fin 3) E)
    (p c : E[X]) (hp : p.eval₂ ι ζ = 0) : (c * p).eval₂ ι ζ = 0 := by
  induction c using Polynomial.induction_on' with
  | add c₁ c₂ h₁ h₂ => rw [add_mul, eval₂_add, h₁, h₂, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, mul_comm (X ^ n) p, C_mul', eval₂_smul,
      psi_mul_X_pow, hp, zero_mul, mul_zero]

theorem psi_main (σ : E →+* E) (hσ3 : ∀ a, σ (σ (σ a)) = a) {x : E} (hσx : σ x = x)
    {ζ : Matrix (Fin 3) (Fin 3) E} (hζA : InA σ x ζ) {q : E[X]} (hqm : q.Monic)
    (hqi : Irreducible q) (hqd : q.degree = 3) (hq0 : q.eval₂ (iota σ) ζ = 0) :
    ∃ y : E[X], q ∣ y * y.map σ * (y.map σ).map σ - C x := by
  have hsmall : ∀ p : E[X], p.eval₂ (iota σ) ζ = 0 → p.degree < q.degree → p = 0 := by
    intro p hp hdeg
    by_contra hp0
    have hnd : ¬ q ∣ p := fun hdvd => hp0 (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg)
    obtain ⟨a, b, hab⟩ := (hqi.coprime_iff_not_dvd).2 hnd
    have h1 : (1 : E[X]).eval₂ (iota σ) ζ = 0 := by
      rw [← hab, eval₂_add, psi_ideal _ _ q a hq0, psi_ideal _ _ p b hp, add_zero]
    rw [eval₂_one] at h1
    exact one_ne_zero h1
  have hquad : ∀ w : Fin 3 → E,
      (C (w 2) * X ^ 2 + C (w 1) * X + C (w 0) : E[X]).eval₂ (iota σ) ζ =
        iota σ (w 2) * (ζ * ζ) + iota σ (w 1) * ζ + iota σ (w 0) := by
    intro w
    rw [eval₂_add, eval₂_add, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial, eval₂_monomial,
      eval₂_monomial, eval₂_C, pow_two, pow_one]
  have hquadA : ∀ w : Fin 3 → E,
      InA σ x (iota σ (w 2) * (ζ * ζ) + iota σ (w 1) * ζ + iota σ (w 0)) := fun w =>
    (((InA.iota σ hσ3 x (w 2)).mul (hζA.mul hζA)).add ((InA.iota σ hσ3 x (w 1)).mul hζA)).add
      (InA.iota σ hσ3 x (w 0))
  have hquadd : ∀ w : Fin 3 → E,
      (C (w 2) * X ^ 2 + C (w 1) * X + C (w 0) : E[X]).degree < q.degree := by
    intro w
    rw [hqd]
    exact lt_of_le_of_lt degree_quadratic_le (by decide)
  -- the matrix of first rows of `1, ζ, ζ²`
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 3) (Fin 3) E,
      N = Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) E) 0, ζ 0, (ζ * ζ) 0] := ⟨_, rfl⟩
  have hrow : ∀ (w : Fin 3 → E) (j : Fin 3),
      (iota σ (w 2) * (ζ * ζ) + iota σ (w 1) * ζ + iota σ (w 0)) 0 j = (w ᵥ* N) j := by
    intro w j
    rw [hN]
    generalize ζ * ζ = Z2
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul,
      dotProduct, iota_apply]
    fin_cases j <;> simp <;> ring
  have hNdet : N.det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have hz : iota σ (w 2) * (ζ * ζ) + iota σ (w 1) * ζ + iota σ (w 0) = 0 :=
      (hquadA w).eq_zero_of_row (fun j => by rw [hrow w j, hw]; rfl)
    have hp := hsmall _ (by rw [hquad w, hz]) (hquadd w)
    apply hw0
    have c0 := congrArg (fun p : E[X] => p.coeff 0) hp
    have c1 := congrArg (fun p : E[X] => p.coeff 1) hp
    have c2 := congrArg (fun p : E[X] => p.coeff 2) hp
    simp at c0 c1 c2
    funext j
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → E, v ᵥ* N = PiM x 0 := by
    refine ⟨PiM x 0 ᵥ* N⁻¹, ?_⟩
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.2 hNdet),
      Matrix.vecMul_one]
  obtain ⟨y, hydef⟩ : ∃ y : E[X], y = C (v 2) * X ^ 2 + C (v 1) * X + C (v 0) := ⟨_, rfl⟩
  have hy : y.eval₂ (iota σ) ζ = PiM x := by
    rw [hydef, hquad v]
    have hz : iota σ (v 2) * (ζ * ζ) + iota σ (v 1) * ζ + iota σ (v 0) - PiM x = 0 :=
      ((hquadA v).sub (InA.PiM σ hσx)).eq_zero_of_row (fun j => by
        rw [Matrix.sub_apply, hrow v j, hv, sub_self])
    exact sub_eq_zero.1 hz
  have hsemi : ∀ p : E[X], PiM x * p.eval₂ (iota σ) ζ = (p.map σ * y).eval₂ (iota σ) ζ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [eval₂_add, mul_add, h₁, h₂, Polynomial.map_add, add_mul, eval₂_add]
    | monomial n a =>
      have e : (monomial n a).map σ * y = (σ a) • (y * X ^ n) := by
        rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_comm (X ^ n) y,
          C_mul']
      rw [e, eval₂_smul, psi_mul_X_pow, hy, eval₂_monomial, ← mul_assoc, PiM_iota σ hσ3,
        mul_assoc]
  have hy1 : (y.map σ * y).eval₂ (iota σ) ζ = PiM x * PiM x := by rw [← hsemi, hy]
  have hy2 : ((y.map σ * y).map σ * y).eval₂ (iota σ) ζ = PiM x * PiM x * PiM x := by
    rw [← hsemi, hy1, mul_assoc]
  have hP : (y * y.map σ * (y.map σ).map σ - C x).eval₂ (iota σ) ζ = 0 := by
    have e : y * y.map σ * (y.map σ).map σ = (y.map σ * y).map σ * y := by
      rw [Polynomial.map_mul]; ring
    rw [eval₂_sub, e, hy2, eval₂_C, PiM_cube σ hσx, sub_self]
  refine ⟨y, ?_⟩
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hqm]
  apply hsmall
  · have hdiv := Polynomial.modByMonic_add_div (y * y.map σ * (y.map σ).map σ - C x) q
    have e : (y * y.map σ * (y.map σ).map σ - C x) %ₘ q =
        (y * y.map σ * (y.map σ).map σ - C x) -
          ((y * y.map σ * (y.map σ).map σ - C x) /ₘ q) * q := by
      linear_combination hdiv
    rw [e, eval₂_sub, hP, psi_ideal _ _ q _ hq0, sub_zero]
  · exact Polynomial.degree_modByMonic_lt _ hqm

end Psi

section Final

/-- Part A: the interface. -/
theorem partA {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (e : (E ≃ₐ[K] E) ≃* Equiv.Perm (Fin 3)) (s₁ s₂ : E ≃ₐ[K] E) (x : E)
    (h1 : s₁ ≠ 1) (h11 : s₁ * s₁ = 1) (h2 : s₂ ≠ 1) (h22 : s₂ * s₂ = 1) (h12 : s₁ ≠ s₂)
    (hx : x ≠ 0) (hx1 : s₁ x = x⁻¹) (hx2 : s₂ x = x⁻¹)
    (hN : ¬ ∃ y : E, y * (s₁ * s₂) y * (s₁ * s₂) ((s₁ * s₂) y) = x) :
    ∃ (t : K) (y : E[X]), Irreducible ((shanks t).map (algebraMap K E)) ∧
      (shanks t).map (algebraMap K E) ∣
        y * y.map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) *
          (y.map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E)).map ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) -
        C x := by
  obtain ⟨e3, eb, hfix, ⟨c, hc0, hs1c, hc⟩, ⟨d, hs1d, hd⟩⟩ :=
    galois_data e s₁ s₂ h1 h11 h2 h22 h12
  have es : ∀ a : E, s₁ (s₁ a) = a := fun a => by
    have := DFunLike.congr_fun h11 a
    simpa [AlgEquiv.mul_apply] using this
  have hσx : (s₁ * s₂) x = x := by rw [AlgEquiv.mul_apply, hx2, map_inv₀, hx1, inv_inv]
  obtain ⟨ζ, t, hσt, hτt, hζA, hrel, hns⟩ :=
    matrix_main ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) (s₁ : E →+* E) e3 eb hx hσx hx1 hN hc0 hs1c hc
      hs1d hd
  obtain ⟨t₀, ht₀⟩ := hfix t hτt hσt
  have hnr := no_root ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) (s₁ : E →+* E) e3 es eb hσx hN hσt hτt
    hζA hrel hns
  have hirr : Irreducible ((shanks t₀).map (algebraMap K E)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [B_gE_natDegree]; decide
    · intro z hz
      apply hnr z
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, B_eval₂_shanks, ht₀] at hz
      exact hz
  have hσt3 : ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) (t + 3) = t + 3 := by
    rw [map_add, hσt, map_ofNat]
  have hq0 : ((shanks t₀).map (algebraMap K E)).eval₂
      (iota ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E)) ζ = 0 := by
    have h3 : (algebraMap K E) 3 = 3 := map_ofNat _ 3
    have hq : (shanks t₀).map (algebraMap K E) = X ^ 3 - C t * X ^ 2 - C (t + 3) * X - 1 := by
      simp [shanks, ht₀, h3]
    rw [hq, eval₂_sub, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_one, C_mul_X_pow_eq_monomial,
      C_mul_X_eq_monomial, eval₂_monomial, eval₂_monomial, iota_fixed _ hσt, iota_fixed _ hσt3]
    simp only [pow_succ, pow_zero, one_mul, smul_mul_assoc]
    exact hrel
  have hqd : ((shanks t₀).map (algebraMap K E)).degree = 3 := by
    rw [Polynomial.degree_eq_natDegree (B_gE_monic t₀).ne_zero, B_gE_natDegree]
    rfl
  obtain ⟨y, hy⟩ := psi_main ((s₁ * s₂ : E ≃ₐ[K] E) : E →+* E) e3 hσx hζA (B_gE_monic t₀) hirr
    hqd hq0
  exact ⟨t₀, y, hirr, hy⟩

end Final

end OMA.P298362

theorem OMA.solution : type_of% @OMA.S_mo_298362.main := by
  intro K E _ _ _ _ _ e s₁ s₂ x h1 h11 h2 h22 h12 hx hx1 hx2 hN
  obtain ⟨t, y, hirr, hdvd⟩ := OMA.P298362.partA e s₁ s₂ x h1 h11 h2 h22 h12 hx hx1 hx2 hN
  exact OMA.P298362.partB e s₁ s₂ x t y hirr hdvd
