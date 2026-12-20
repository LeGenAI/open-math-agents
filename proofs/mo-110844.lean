import OMAStatements.S_mo_110844
import Mathlib

namespace Sol

theorem hodge_false {d e : ℤ} (h : OMA.S_mo_110844.hodge d e) (hd : 0 < d) (he : 0 ≤ e) :
    False := by
  obtain ⟨u, v, hu, hv, hh⟩ := h
  have h1 := hh v (-u) (by ring)
  have h2 : 0 < v ^ 2 * d := mul_pos (pow_pos hv 2) hd
  have h3 : 0 ≤ (-u) ^ 2 * e := mul_nonneg (sq_nonneg _) he
  linarith

def two {G : Type} [Group G] (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {x | x = 1 ∨ x = s}
  mul_mem' := by
    intro a b ha hb
    have ha' : a = 1 ∨ a = s := ha
    have hb' : b = 1 ∨ b = s := hb
    show a * b = 1 ∨ a * b = s
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rw [h1, h2]
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul s)
    · exact Or.inr (mul_one s)
    · exact Or.inl hs
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro x hx
    have hx' : x = 1 ∨ x = s := hx
    show x⁻¹ = 1 ∨ x⁻¹ = s
    rcases hx' with h1 | h1 <;> rw [h1]
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hs)

theorem mem_two {G : Type} [Group G] (s : G) (hs : s * s = 1) (x : G) :
    x ∈ two s hs ↔ x = 1 ∨ x = s := Iff.rfl

theorem two_normal {G : Type} [Group G] (s : G) (hs : s * s = 1)
    (hc : ∀ g : G, g * s = s * g) : (two s hs).Normal := by
  constructor
  intro n hn g
  rw [mem_two] at hn ⊢
  rcases hn with h1 | h1 <;> rw [h1]
  · left; simp
  · right; rw [hc g, mul_inv_cancel_right]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  intro I instI d G instG H s K Y instY q hd hsum hhod hfin hidx hsH hss hcos hcomm hsurj hker
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < d i := by
    by_contra hcon
    push_neg at hcon
    have hle : ∑ i, d i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
    linarith
  have huniq : ∀ i, i = i0 := by
    intro i
    by_contra hne
    exact Sol.hodge_false (hhod i0 i (Ne.symm hne)) hi0 (hd i)
  have hK0 : K i0 = ⊤ := by
    have hf := hfin i0 hi0
    have hne : (K i0).index ≠ 0 := hf.index_ne_zero
    have hle : (K i0).index ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      apply Sol.hodge_false (hidx i0 hf hgt) hi0
      have h1 : (1 : ℤ) ≤ ((K i0).index : ℤ) := by exact_mod_cast hgt.le
      exact mul_nonneg (sub_nonneg.mpr h1) (hd i0)
    exact Subgroup.index_eq_one.mp (by omega)
  have hss0 : s i0 * s i0 = 1 := hss i0
  have hcent : ∀ g : G, g * s i0 = s i0 * g := by
    intro g
    rcases hcos i0 g with hg | hg
    · exact hcomm i0 ⟨g, hg⟩ (by rw [hK0]; exact Subgroup.mem_top _)
    · have hc : g * s i0 * s i0 = s i0 * (g * s i0) :=
        hcomm i0 ⟨g * s i0, hg⟩ (by rw [hK0]; exact Subgroup.mem_top _)
      have e1 : g = s i0 * (g * s i0) := by rw [← hc, mul_assoc, hss0, mul_one]
      calc g * s i0 = s i0 * (g * s i0) * s i0 := by rw [← e1]
        _ = s i0 * g * (s i0 * s i0) := by simp only [mul_assoc]
        _ = s i0 * g := by rw [hss0, mul_one]
  haveI hnorm := Sol.two_normal (s i0) hss0 hcent
  have hkerle : q.ker ≤ Sol.two (s i0) hss0 := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨i, rfl⟩
    rw [huniq i]
    exact (Sol.mem_two (s i0) hss0 (s i0)).mpr (Or.inr rfl)
  have hqs : q (s i0) = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.subset_normalClosure ⟨i0, rfl⟩
  have hinj : Function.Injective (q.comp H.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : (x : G) ∈ q.ker := by
      rw [MonoidHom.mem_ker]
      simpa using hx
    rcases (Sol.mem_two (s i0) hss0 (x : G)).mp (hkerle hx') with h3 | h3
    · exact Subtype.ext h3
    · exfalso
      apply hsH i0
      rw [← h3]
      exact x.2
  have hsurj' : Function.Surjective (q.comp H.subtype) := by
    intro y
    obtain ⟨g, rfl⟩ := hsurj y
    rcases hcos i0 g with hg | hg
    · exact ⟨⟨g, hg⟩, by simp⟩
    · refine ⟨⟨g * s i0, hg⟩, ?_⟩
      simp [hqs]
  refine ⟨fun i => ?_, ⟨hinj, hsurj'⟩⟩
  rw [huniq i]
  exact hK0
