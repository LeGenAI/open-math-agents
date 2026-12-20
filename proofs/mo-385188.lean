import OMAStatements.S_mo_385188
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

namespace Sol

open OMA.S_mo_385188

variable {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}

theorem cond_ext {p q : EastonCond Q} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Change one coordinate of an Easton condition. -/
def upd (q : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : EastonCond Q where
  val := Function.update q.val κ v
  bounded := by
    obtain ⟨b, hb⟩ := q.bounded
    refine ⟨max b κ, fun i hi => ?_⟩
    by_cases hik : i = κ
    · rw [hik]
      exact le_max_right _ _
    · rw [Function.update_of_ne hik] at hi
      exact le_trans (hb i hi) (le_max_left _ _)
  easton := by
    intro μ hμ
    obtain ⟨α, hα, hαμ⟩ := q.easton μ hμ
    by_cases hκ : κ < μ
    · refine ⟨max α κ, max_lt hα hκ, fun i hi hv => ?_⟩
      by_cases hik : i = κ
      · rw [hik]
        exact le_max_right _ _
      · rw [Function.update_of_ne hik] at hv
        exact le_trans (hαμ i hi hv) (le_max_left _ _)
    · refine ⟨α, hα, fun i hi hv => ?_⟩
      have hik : i ≠ κ := by
        intro e
        rw [e] at hi
        exact hκ hi
      rw [Function.update_of_ne hik] at hv
      exact hαμ i hi hv

theorem upd_self (q : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : (upd q κ v).val κ = v := by
  show Function.update q.val κ v κ = v
  exact Function.update_self κ v q.val

theorem upd_ne (q : EastonCond Q) {κ i : I} (v : (Q κ).Carrier) (h : i ≠ κ) :
    (upd q κ v).val i = q.val i := by
  show Function.update q.val κ v i = q.val i
  exact Function.update_of_ne h v q.val

/-- Swap the two factors at coordinate `κ`. -/
def swap (κ : I) (q : EastonCond Q × EastonCond Q) : EastonCond Q × EastonCond Q :=
  (upd q.1 κ (q.2.val κ), upd q.2 κ (q.1.val κ))

theorem swap_fst_self (κ : I) (q : EastonCond Q × EastonCond Q) :
    (swap κ q).1.val κ = q.2.val κ :=
  upd_self _ _ _

theorem swap_snd_self (κ : I) (q : EastonCond Q × EastonCond Q) :
    (swap κ q).2.val κ = q.1.val κ :=
  upd_self _ _ _

theorem swap_mk_fst_self (κ : I) (q1 q2 : EastonCond Q) :
    (swap κ (q1, q2)).1.val κ = q2.val κ :=
  upd_self _ _ _

theorem swap_swap (κ : I) (q : EastonCond Q × EastonCond Q) : swap κ (swap κ q) = q := by
  obtain ⟨q1, q2⟩ := q
  refine Prod.ext (cond_ext ?_) (cond_ext ?_)
  · show Function.update (Function.update q1.val κ (q2.val κ)) κ
      (Function.update q2.val κ (q1.val κ) κ) = q1.val
    rw [Function.update_self, Function.update_idem, Function.update_eq_self]
  · show Function.update (Function.update q2.val κ (q1.val κ)) κ
      (Function.update q1.val κ (q2.val κ) κ) = q2.val
    rw [Function.update_self, Function.update_idem, Function.update_eq_self]

theorem swap_fix (κ : I) (q : EastonCond Q × EastonCond Q) (h : q.1.val κ = q.2.val κ) :
    swap κ q = q := by
  obtain ⟨q1, q2⟩ := q
  have h' : q1.val κ = q2.val κ := h
  refine Prod.ext (cond_ext ?_) (cond_ext ?_)
  · show Function.update q1.val κ (q2.val κ) = q1.val
    rw [← h', Function.update_eq_self]
  · show Function.update q2.val κ (q1.val κ) = q2.val
    rw [h', Function.update_eq_self]

theorem upd_le {q r : EastonCond Q} {κ : I} {v w : (Q κ).Carrier}
    (h : ∀ i, (Q i).le (q.val i) (r.val i)) (hvw : (Q κ).le v w) :
    EastonCond.le (upd q κ v) (upd r κ w) := by
  intro i
  by_cases hik : i = κ
  · subst hik
    rw [upd_self, upd_self]
    exact hvw
  · rw [upd_ne q v hik, upd_ne r w hik]
    exact h i

theorem upd_le_self {q : EastonCond Q} {κ : I} {v : (Q κ).Carrier}
    (hv : (Q κ).le v (q.val κ)) : EastonCond.le (upd q κ v) q := by
  intro i
  by_cases hik : i = κ
  · subst hik
    rw [upd_self]
    exact hv
  · rw [upd_ne q v hik]
    exact (Q i).le_refl _

theorem swap_le (κ : I) {q r : EastonCond Q × EastonCond Q} (h : ProdCond.le q r) :
    ProdCond.le (swap κ q) (swap κ r) :=
  ⟨upd_le (fun i => h.1 i) (h.2 κ), upd_le (fun i => h.2 i) (h.1 κ)⟩

theorem swap_le_iff (κ : I) {q r : EastonCond Q × EastonCond Q} :
    ProdCond.le q r ↔ ProdCond.le (swap κ q) (swap κ r) := by
  refine ⟨swap_le κ, fun h => ?_⟩
  have h2 := swap_le κ h
  rw [swap_swap, swap_swap] at h2
  exact h2

theorem top_of_gt (q : EastonCond Q) : ∃ b : I, ∀ κ, b < κ → q.val κ = (Q κ).top := by
  obtain ⟨b, hb⟩ := q.bounded
  exact ⟨b, fun κ hκ => Classical.byContradiction fun hne =>
    lt_irrefl b (lt_of_lt_of_le hκ (hb κ hne))⟩

theorem pair_fix_bound (q : EastonCond Q × EastonCond Q) :
    ∃ c : I, ∀ κ, c < κ → swap κ q = q := by
  obtain ⟨b1, h1⟩ := top_of_gt q.1
  obtain ⟨b2, h2⟩ := top_of_gt q.2
  refine ⟨max b1 b2, fun κ hκ => swap_fix κ q ?_⟩
  rw [h1 κ (lt_of_le_of_lt (le_max_left _ _) hκ), h2 κ (lt_of_le_of_lt (le_max_right _ _) hκ)]

theorem name_fix (hI : ∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x : ι, f x < b)
    (a : ForcingName (EastonCond Q × EastonCond Q)) :
    ∃ B : I, ∀ κ, B < κ → ForcingName.map (swap κ) a = a := by
  induction a with
  | mk ι sub cond ih =>
    choose Bs hBs using ih
    choose Cs hCs using fun x => pair_fix_bound (cond x)
    obtain ⟨b, hb⟩ := hI ι (fun x => max (Bs x) (Cs x))
    refine ⟨b, fun κ hκ => ?_⟩
    have e1 : (fun x => ForcingName.map (swap κ) (sub x)) = sub := funext fun x =>
      hBs x κ (lt_of_le_of_lt (le_max_left _ _) (lt_trans (hb x) hκ))
    have e2 : (fun x => swap κ (cond x)) = cond := funext fun x =>
      hCs x κ (lt_of_le_of_lt (le_max_right _ _) (lt_trans (hb x) hκ))
    rw [ForcingName.map, e1, e2]

theorem dense (κ : I) (q : EastonCond Q × EastonCond Q) :
    ∃ r, ProdCond.le r q ∧
      ¬ ∃ w : EastonCond Q, EastonCond.le w r.1 ∧ EastonCond.le w (swap κ r).1 := by
  by_cases hc : ∃ u, (Q κ).le u (q.1.val κ) ∧ (Q κ).le u (q.2.val κ)
  · obtain ⟨u, hu1, hu2⟩ := hc
    obtain ⟨y, z, hy, hz, hyz⟩ := (Q κ).splitting u
    refine ⟨(upd q.1 κ y, upd q.2 κ z),
      ⟨upd_le_self ((Q κ).le_trans _ _ _ hy hu1), upd_le_self ((Q κ).le_trans _ _ _ hz hu2)⟩,
      ?_⟩
    rintro ⟨w, hw1, hw2⟩
    apply hyz
    refine ⟨w.val κ, ?_, ?_⟩
    · have h1 : (Q κ).le (w.val κ) ((upd q.1 κ y).val κ) := hw1 κ
      rw [upd_self] at h1
      exact h1
    · have h2 := hw2 κ
      rw [swap_mk_fst_self, upd_self] at h2
      exact h2
  · refine ⟨q, ⟨fun i => (Q i).le_refl _, fun i => (Q i).le_refl _⟩, ?_⟩
    rintro ⟨w, hw1, hw2⟩
    apply hc
    refine ⟨w.val κ, hw1 κ, ?_⟩
    have h2 := hw2 κ
    rw [swap_fst_self] at h2
    exact h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  intro I iI hI Q p a
  obtain ⟨B, hB⟩ := Sol.name_fix hI a
  obtain ⟨c, hc⟩ := Sol.pair_fix_bound p
  obtain ⟨κ, hκ0⟩ := hI Unit (fun _ => max B c)
  have hκ := hκ0 ()
  exact ⟨Sol.swap κ, κ, Sol.swap_swap κ, fun q r => Sol.swap_le_iff κ,
    hc κ (lt_of_le_of_lt (le_max_right _ _) hκ), hB κ (lt_of_le_of_lt (le_max_left _ _) hκ),
    fun q => ⟨Sol.swap_fst_self κ q, Sol.swap_snd_self κ q⟩, Sol.dense κ⟩
