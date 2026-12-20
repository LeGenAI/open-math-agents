import OMAStatements.S_mo_315993
import Mathlib

namespace Sol

section General

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem part_i (a b : OMA.S_mo_315993.Amp W) (ha : OMA.S_mo_315993.physical a)
    (hb : OMA.S_mo_315993.physical b) :
    (OMA.S_mo_315993.transv a = OMA.S_mo_315993.transv b ↔
      ∃ s, OMA.S_mo_315993.shift a s = b) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  change a0 = a3 at ha
  change b0 = b3 at hb
  simp only [OMA.S_mo_315993.transv, OMA.S_mo_315993.shift, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨b0 - a0, ?_, h1, h2, ?_⟩
    · abel
    · rw [← ha, ← hb]
      abel
  · rintro ⟨s, -, h1, h2, -⟩
    exact ⟨h1, h2⟩

theorem part_iii (B : OMA.S_mo_315993.Form W) (a : OMA.S_mo_315993.Amp W)
    (ha : OMA.S_mo_315993.physical a) (s : W) :
    OMA.S_mo_315993.physical (OMA.S_mo_315993.shift a s) ∧
      OMA.S_mo_315993.square B (OMA.S_mo_315993.shift a s) = OMA.S_mo_315993.square B a := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  change a0 = a3 at ha
  constructor
  · show a0 + s = a3 + s
    rw [ha]
  · show B a1 a1 + B a2 a2 + B (a3 + s) (a3 + s) - B (a0 + s) (a0 + s) =
      B a1 a1 + B a2 a2 + B a3 a3 - B a0 a0
    rw [ha]
    ring

theorem part_iv (B : OMA.S_mo_315993.Form W) :
    (∀ a : OMA.S_mo_315993.Amp W, OMA.S_mo_315993.physical a →
      0 ≤ OMA.S_mo_315993.square B a) ↔ ∀ x, 0 ≤ B x x := by
  constructor
  · intro h x
    have h' := h (0, x, 0, 0) rfl
    have e : OMA.S_mo_315993.square B ((0, x, 0, 0) : OMA.S_mo_315993.Amp W) = B x x := by
      simp [OMA.S_mo_315993.square]
    rw [e] at h'
    exact h'
  · intro h a ha
    obtain ⟨a0, a1, a2, a3⟩ := a
    change a0 = a3 at ha
    show 0 ≤ B a1 a1 + B a2 a2 + B a3 a3 - B a0 a0
    rw [ha]
    have h1 := h a1
    have h2 := h a2
    linarith

theorem exists_neg_one (B : OMA.S_mo_315993.Form W) (hsymm : ∀ x y, B x y = B y x) (e f : W)
    (hee : B e e = 0) (hef : B e f ≠ 0) : ∃ x : W, B x x = -1 := by
  refine ⟨f - ((B f f + 1) / (2 * B e f)) • e, ?_⟩
  have hfe : B f e = B e f := hsymm f e
  have key : (B f f + 1) / (2 * B e f) * B e f = (B f f + 1) / 2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hef]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hfe, hee]
  linear_combination (-2 : ℝ) * key

theorem no_vacuum (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (vac : H) (ann cre : H →ₗ[ℂ] H) (hvac : ‖vac‖ = 1) (hann : ann vac = 0)
    (hadj : ∀ u v, inner ℂ u (ann v) = inner ℂ (cre u) v) (r : ℝ) (hr : r < 0) :
    ann (cre vac) - cre (ann vac) ≠ (r : ℂ) • vac := by
  intro heq
  rw [hann, map_zero, sub_zero] at heq
  have h1 := hadj vac (cre vac)
  rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hvac] at h1
  have h3 : (r : ℂ) * ((1 : ℝ) : ℂ) ^ 2 = ((‖cre vac‖ : ℝ) : ℂ) ^ 2 := h1
  have h4 : r * 1 ^ 2 = ‖cre vac‖ ^ 2 := by exact_mod_cast h3
  nlinarith [sq_nonneg ‖cre vac‖]

theorem obstruct (br : W → W → W) (B : OMA.S_mo_315993.Form W)
    (hm : OMA.S_mo_315993.metric br B) (he : ∃ h e, e ≠ 0 ∧ br h e = e) :
    OMA.S_mo_315993.obstructed B := by
  obtain ⟨hsymm, hnd, hinv⟩ := hm
  obtain ⟨h, e, he0, hbe⟩ := he
  have hee : B e e = 0 := by
    have h2 := hinv h e e
    rw [hbe] at h2
    linarith
  obtain ⟨f, hef⟩ : ∃ f, B e f ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (hnd e hc)
  obtain ⟨x, hxx⟩ := exists_neg_one B hsymm e f hee hef
  have hsq : OMA.S_mo_315993.square B ((0, x, 0, 0) : OMA.S_mo_315993.Amp W) = -1 := by
    simp [OMA.S_mo_315993.square, hxx]
  refine ⟨(0, x, 0, 0), rfl, ?_, hsq, ?_⟩
  · intro h0
    have hx0 : x = 0 := congrArg Prod.fst h0
    rw [hx0] at hxx
    simp at hxx
  · intro H _ _ vac ann cre hvac hann hadj
    rw [hsq]
    exact no_vacuum H vac ann cre hvac hann hadj (-1) (by norm_num)

theorem causal_zero (B : OMA.S_mo_315993.Form W) (f g : OMA.S_mo_315993.Event → W)
    (hsep : OMA.S_mo_315993.separated f g) : OMA.S_mo_315993.causal B f g = 0 := by
  have hz : ∀ (p : OMA.S_mo_315993.Event) (z : OMA.S_mo_315993.Space),
      (B (f p) (g (p.1 + ‖z‖, p.2 + z)) - B (f p) (g (p.1 - ‖z‖, p.2 + z))) / ‖z‖ = 0 := by
    intro p z
    by_cases hf : f p = 0
    · simp [hf]
    · have h1 : g (p.1 + ‖z‖, p.2 + z) = 0 := by
        by_contra hg
        have h3 := hsep p (p.1 + ‖z‖, p.2 + z) hf hg
        simp at h3
      have h2 : g (p.1 - ‖z‖, p.2 + z) = 0 := by
        by_contra hg
        have h3 := hsep p (p.1 - ‖z‖, p.2 + z) hf hg
        simp at h3
      simp [h1, h2]
  unfold OMA.S_mo_315993.causal
  simp only [hz, MeasureTheory.integral_zero]

end General

def trForm : OMA.S_mo_315993.Form OMA.S_mo_315993.Mat :=
  LinearMap.mk₂ ℝ (fun x y : OMA.S_mo_315993.Mat => (x * y).trace)
    (fun x1 x2 y => by simp only [Matrix.add_mul, Matrix.trace_add])
    (fun c x y => by simp only [Matrix.smul_mul, Matrix.trace_smul])
    (fun x y1 y2 => by simp only [Matrix.mul_add, Matrix.trace_add])
    (fun c x y => by simp only [Matrix.mul_smul, Matrix.trace_smul])

theorem trForm_metric : OMA.S_mo_315993.metric OMA.S_mo_315993.comm trForm := by
  refine ⟨fun x y => ?_, fun x hx => ?_, fun h x y => ?_⟩
  · show (x * y).trace = (y * x).trace
    exact Matrix.trace_mul_comm x y
  · ext i j
    have h := hx (Matrix.single j i 1)
    change (x * Matrix.single j i 1).trace = 0 at h
    rw [Matrix.trace_mul_single] at h
    simpa using h
  · show ((h * x - x * h) * y).trace + (x * (h * y - y * h)).trace = 0
    have hc := Matrix.trace_mul_comm h (x * y)
    rw [Matrix.mul_assoc] at hc
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc, hc]
    ring

theorem exists_he : ∃ h e : OMA.S_mo_315993.Mat, e ≠ 0 ∧ OMA.S_mo_315993.comm h e = e := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_, ?_⟩
  · intro h0
    have h1 := congrFun (congrFun h0 0) 1
    simp at h1
  · unfold OMA.S_mo_315993.comm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_315993.main := by
  refine ⟨?_, ⟨Sol.trForm, Sol.trForm_metric, fun _ _ => rfl⟩, ?_⟩
  · intro W _ _ B
    exact ⟨fun a b ha hb => Sol.part_i a b ha hb, fun p => ⟨(0, p.1, p.2, 0), rfl, rfl⟩,
      fun a ha s => Sol.part_iii B a ha s, Sol.part_iv B,
      fun br hm he => Sol.obstruct br B hm he, fun f g hs => Sol.causal_zero B f g hs⟩
  · intro B hB
    exact Sol.obstruct _ B hB Sol.exists_he
