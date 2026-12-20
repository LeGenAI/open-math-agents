import OMAStatements.S_mo_166193
import Mathlib

namespace Sol

/-- Expanding a list of zeros gives zero. -/
theorem expand_eq_zero {K : Type} (add : K → K → K) (zero : K) (h0 : add zero zero = zero)
    (l : List K) (hl : ∀ t ∈ l, t = zero) : OMA.S_mo_166193.expand add zero l = zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [OMA.S_mo_166193.expand]
    rw [hl x (by simp), ih (fun t ht => hl t (by simp [ht])), h0]

/-- If every entry has weight at least one, the weighted sum is at least the length. -/
theorem length_le_sum {X : Type} (d : X → Nat) (l : List X) (h : ∀ x ∈ l, 1 ≤ d x) :
    l.length ≤ OMA.S_mo_166193.sum d l := by
  induction l with
  | nil => simp [OMA.S_mo_166193.sum]
  | cons x xs ih =>
    simp only [OMA.S_mo_166193.sum, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem sum_succ_pos (l : List Nat) (hl : l ≠ []) :
    0 < OMA.S_mo_166193.sum (fun j => j + 1) l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [OMA.S_mo_166193.sum]
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K zero add deg bad rank det terms factors h0 hdeg hrank hexp hterm
  have part1 : (∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q := by
    intro hbad q
    have hdpos : ∀ i, 1 ≤ deg i := by
      intro i
      have h1 := hdeg i
      have h2 := Sol.sum_succ_pos (bad i) (hbad i)
      omega
    obtain ⟨t, ht, htz⟩ : ∃ t ∈ terms q, t ≠ zero := by
      by_contra hcon
      push_neg at hcon
      exact hexp q (Sol.expand_eq_zero add zero h0 (terms q) hcon)
    obtain ⟨hlen, z, hz⟩ := hterm q t ht htz
    have hle := Sol.length_le_sum deg (factors q t) (fun x _ => hdpos x)
    omega
  refine ⟨part1, ?_⟩
  intro hsurj
  constructor
  · intro hdet i hnil
    obtain ⟨q, hq⟩ := hsurj i
    have h1 := hdeg i
    rw [hnil] at h1
    have h3 : OMA.S_mo_166193.sum (fun j => j + 1) ([] : List Nat) = 0 := rfl
    have h2 := hdet q
    omega
  · intro hbad q
    have h1 := part1 hbad q
    have h2 := hrank q
    omega
