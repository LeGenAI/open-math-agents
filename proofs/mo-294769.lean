import OMAStatements.S_mo_294769
import Mathlib.Tactic

namespace Sol

theorem total_lin {P : Type} (a b : Int) (K Q F : P → Int) (l : List P) :
    OMA.S_mo_294769.total (fun q => a * K q + b * Q q + F q) l
      = a * OMA.S_mo_294769.total K l + b * OMA.S_mo_294769.total Q l
        + OMA.S_mo_294769.total F l := by
  induction l with
  | nil => simp [OMA.S_mo_294769.total]
  | cons x xs ih =>
    simp only [OMA.S_mo_294769.total, ih]
    ring

theorem total_congr {P : Type} (D E : P → Int) (h : ∀ q, D q = E q) (l : List P) :
    OMA.S_mo_294769.total D l = OMA.S_mo_294769.total E l := by
  have hDE : D = E := funext h
  rw [hDE]

theorem total_nonneg {P : Type} (D : P → Int) (h : ∀ q, 0 ≤ D q) :
    ∀ l : List P, 0 ≤ OMA.S_mo_294769.total D l := by
  intro l
  induction l with
  | nil => simp [OMA.S_mo_294769.total]
  | cons x xs ih =>
    simp only [OMA.S_mo_294769.total]
    have hx := h x
    omega

theorem total_zero_of_nonneg {P : Type} (D : P → Int) (h : ∀ q, 0 ≤ D q) :
    ∀ l : List P, OMA.S_mo_294769.total D l = 0 → ∀ p ∈ l, D p = 0 := by
  intro l
  induction l with
  | nil =>
    intro _ p hp
    simp at hp
  | cons x xs ih =>
    intro h0 p hp
    simp only [OMA.S_mo_294769.total] at h0
    have hx := h x
    have hxs := total_nonneg D h xs
    have hx0 : D x = 0 := by omega
    have hxs0 : OMA.S_mo_294769.total D xs = 0 := by omega
    rcases List.mem_cons.mp hp with hpx | hpxs
    · rw [hpx]; exact hx0
    · exact ih hxs0 p hpxs

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_294769.main := by
  intro g S M C f point family closedS closedM hpoint hK hpt hlin hsec himg
  refine ⟨fun n => OMA.S_mo_294769.image f (OMA.S_mo_294769.sectionExists C
      (fun s p => ((n:Int)+1) * (C s).K p + (-(((n:Int)+1) * (2*g-2))) * point s p)), ?_, ?_⟩
  · intro n
    apply himg
    apply hsec
    exact hlin (fun s => (C s).K) point hK hpt ((n:Int)+1) (-(((n:Int)+1) * (2*g-2)))
  · intro x
    constructor
    · rintro ⟨n, s, hfs, F, hF, hnn⟩
      refine ⟨s, hfs, n, F, hF, ?_⟩
      intro p
      have hpe : ∀ q, point s q = (C s).pt q := by
        intro q
        by_cases hq : q = (C s).mark
        · rw [hq, (hpoint s).1, (C s).ptMark]
        · rw [(hpoint s).2 q hq, (C s).ptOther q hq]
      obtain ⟨l, hpl, hKl, hFl, hptl⟩ := (C s).degrees F hF p
      have htot : OMA.S_mo_294769.total
          (fun q => ((n:Int)+1) * (C s).K q + (-(((n:Int)+1) * (2*g-2))) * point s q + F q)
            l = 0 := by
        rw [Sol.total_lin ((n:Int)+1) (-(((n:Int)+1) * (2*g-2))) (C s).K (point s) F l, hKl,
          Sol.total_congr (point s) (C s).pt hpe l, hptl, hFl]
        ring
      have hD := Sol.total_zero_of_nonneg
        (fun q => ((n:Int)+1) * (C s).K q + (-(((n:Int)+1) * (2*g-2))) * point s q + F q)
        hnn l htot p hpl
      have hD' : ((n:Int)+1) * (C s).K p + (-(((n:Int)+1) * (2*g-2))) * point s p + F p = 0 :=
        hD
      linear_combination hD'
    · rintro ⟨s, hfs, n, F, hF, heq⟩
      refine ⟨n, s, hfs, F, hF, ?_⟩
      intro p
      have h1 := heq p
      have h2 : ((n:Int)+1) * (C s).K p + (-(((n:Int)+1) * (2*g-2))) * point s p + F p = 0 := by
        linear_combination h1
      show 0 ≤ ((n:Int)+1) * (C s).K p + (-(((n:Int)+1) * (2*g-2))) * point s p + F p
      exact le_of_eq h2.symm
