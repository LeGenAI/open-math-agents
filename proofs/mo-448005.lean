import OMAStatements.S_mo_448005
import Mathlib

namespace Sol

open OMA.S_mo_448005

/-! Structural rules for `IPCProv` -/

theorem cons_sub {Γ Δ : List Form} {A : Form} (h : ∀ x ∈ Γ, x ∈ Δ) :
    ∀ x ∈ A :: Γ, x ∈ A :: Δ := by
  intro x hx
  rcases List.mem_cons.mp hx with hx | hx
  · rw [hx]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h x hx)

theorem ipc_weak {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    ∀ Δ : List Form, (∀ x ∈ Γ, x ∈ Δ) → IPCProv Δ φ := by
  induction h with
  | ax hA => intro Δ hΔ; exact IPCProv.ax (hΔ _ hA)
  | botE _ ih => intro Δ hΔ; exact IPCProv.botE (ih Δ hΔ)
  | andI _ _ ih1 ih2 => intro Δ hΔ; exact IPCProv.andI (ih1 Δ hΔ) (ih2 Δ hΔ)
  | andEL _ ih => intro Δ hΔ; exact IPCProv.andEL (ih Δ hΔ)
  | andER _ ih => intro Δ hΔ; exact IPCProv.andER (ih Δ hΔ)
  | orIL _ ih => intro Δ hΔ; exact IPCProv.orIL (ih Δ hΔ)
  | orIR _ ih => intro Δ hΔ; exact IPCProv.orIR (ih Δ hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hΔ
    exact IPCProv.orE (ih1 Δ hΔ) (ih2 _ (cons_sub hΔ)) (ih3 _ (cons_sub hΔ))
  | impI _ ih => intro Δ hΔ; exact IPCProv.impI (ih _ (cons_sub hΔ))
  | impE _ _ ih1 ih2 => intro Δ hΔ; exact IPCProv.impE (ih1 Δ hΔ) (ih2 Δ hΔ)

theorem ipc_hyp {Γ : List Form} {A : Form} : IPCProv (A :: Γ) A :=
  IPCProv.ax List.mem_cons_self

theorem ipc_wk1 {Γ : List Form} {A B : Form} (h : IPCProv Γ B) : IPCProv (A :: Γ) B :=
  ipc_weak h _ (fun _ hx => List.mem_cons_of_mem _ hx)

theorem ipc_swap_wk {Δ : List Form} {A B C : Form} (h : IPCProv (A :: Δ) C) :
    IPCProv (A :: B :: Δ) C :=
  ipc_weak h _ (cons_sub (fun _ hx => List.mem_cons_of_mem _ hx))

theorem ipc_nnI {Γ : List Form} {X : Form} (h : IPCProv Γ X) : IPCProv Γ X.neg.neg :=
  IPCProv.impI (IPCProv.impE ipc_hyp (ipc_wk1 h))

theorem ipc_neg3 {Γ : List Form} {X : Form} (h : IPCProv Γ X.neg.neg.neg) : IPCProv Γ X.neg :=
  IPCProv.impI (IPCProv.impE (ipc_wk1 h) (ipc_nnI ipc_hyp))

theorem nn_map {Γ : List Form} {X Y : Form} (f : IPCProv (X :: Γ) Y)
    (h : IPCProv Γ X.neg.neg) : IPCProv Γ Y.neg.neg :=
  IPCProv.impI (IPCProv.impE (ipc_wk1 h)
    (IPCProv.impI (IPCProv.impE (ipc_wk1 ipc_hyp) (ipc_swap_wk f))))

theorem nn_impE {Γ : List Form} {X Y : Form} (h : IPCProv Γ (Form.imp X Y).neg.neg)
    (hX : IPCProv Γ X.neg.neg) : IPCProv Γ Y.neg.neg :=
  IPCProv.impI (IPCProv.impE (ipc_wk1 hX) (IPCProv.impI
    (IPCProv.impE (ipc_wk1 (ipc_wk1 h)) (IPCProv.impI
      (IPCProv.impE (ipc_wk1 (ipc_wk1 ipc_hyp)) (IPCProv.impE ipc_hyp (ipc_wk1 ipc_hyp)))))))

theorem negOrE {Δ : List Form} {X Y Z : Form} (h : IPCProv Δ (Form.and X.neg Y.neg).neg)
    (h1 : IPCProv (X :: Δ) Z) (h2 : IPCProv (Y :: Δ) Z) : IPCProv Δ Z.neg.neg :=
  IPCProv.impI (IPCProv.impE (ipc_wk1 h) (IPCProv.andI
    (IPCProv.impI (IPCProv.impE (ipc_wk1 ipc_hyp) (ipc_swap_wk h1)))
    (IPCProv.impI (IPCProv.impE (ipc_wk1 ipc_hyp) (ipc_swap_wk h2)))))

/-! Kripke soundness -/

theorem forces_mono {W : Type} (M : KripkeModel W) (φ : Form) :
    ∀ w v : W, M.le w v → Forces M w φ → Forces M v φ := by
  induction φ with
  | var p => intro w v h hw; exact M.val_mono w v h p hw
  | bot => intro w v _ hw; exact hw
  | and A B ihA ihB =>
    intro w v h hw
    have hw' : Forces M w A ∧ Forces M w B := hw
    exact (show Forces M v A ∧ Forces M v B from ⟨ihA w v h hw'.1, ihB w v h hw'.2⟩)
  | or A B ihA ihB =>
    intro w v h hw
    rcases (hw : Forces M w A ∨ Forces M w B) with hw | hw
    · exact (show Forces M v A ∨ Forces M v B from Or.inl (ihA w v h hw))
    · exact (show Forces M v A ∨ Forces M v B from Or.inr (ihB w v h hw))
  | imp A B _ _ =>
    intro w v h hw
    exact (show ∀ u : W, M.le v u → Forces M u A → Forces M u B from
      fun u hvu hu => (hw : ∀ u : W, M.le w u → Forces M u A → Forces M u B) u
        (M.le_trans w v u h hvu) hu)

theorem forall_cons {P : Form → Prop} {A : Form} {Γ : List Form} (hA : P A)
    (hΓ : ∀ ψ ∈ Γ, P ψ) : ∀ ψ ∈ A :: Γ, P ψ := by
  intro ψ hψ
  rcases List.mem_cons.mp hψ with h | h
  · rw [h]; exact hA
  · exact hΓ ψ h

theorem soundness {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) {W : Type} (M : KripkeModel W) :
    ∀ w : W, (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ := by
  induction h with
  | ax hA => intro w hw; exact hw _ hA
  | botE _ ih => intro w hw; exact False.elim (ih w hw)
  | @andI Γ A B _ _ ih1 ih2 =>
    intro w hw
    exact (show Forces M w A ∧ Forces M w B from ⟨ih1 w hw, ih2 w hw⟩)
  | @andEL Γ A B _ ih =>
    intro w hw
    exact (ih w hw : Forces M w A ∧ Forces M w B).1
  | @andER Γ A B _ ih =>
    intro w hw
    exact (ih w hw : Forces M w A ∧ Forces M w B).2
  | @orIL Γ A B _ ih =>
    intro w hw
    exact (show Forces M w A ∨ Forces M w B from Or.inl (ih w hw))
  | @orIR Γ A B _ ih =>
    intro w hw
    exact (show Forces M w A ∨ Forces M w B from Or.inr (ih w hw))
  | @orE Γ A B C _ _ _ ih1 ih2 ih3 =>
    intro w hw
    rcases (ih1 w hw : Forces M w A ∨ Forces M w B) with h | h
    · exact ih2 w (forall_cons h hw)
    · exact ih3 w (forall_cons h hw)
  | @impI Γ A B _ ih =>
    intro w hw
    show ∀ v : W, M.le w v → Forces M v A → Forces M v B
    intro v hwv hA
    exact ih v (forall_cons hA (fun ψ hψ => forces_mono M ψ w v hwv (hw ψ hψ)))
  | @impE Γ A B _ _ ih1 ih2 =>
    intro w hw
    exact (ih1 w hw : ∀ v : W, M.le w v → Forces M v A → Forces M v B) w (M.le_refl w)
      (ih2 w hw)

/-! Provability from sets of formulas -/

def SProv (S : Set Form) (φ : Form) : Prop :=
  ∃ L : List Form, (∀ x ∈ L, x ∈ S) ∧ IPCProv L φ

theorem sprov_of_mem {S : Set Form} {φ : Form} (h : φ ∈ S) : SProv S φ :=
  ⟨[φ], fun x hx => by rw [List.mem_singleton.mp hx]; exact h, IPCProv.ax List.mem_cons_self⟩

theorem sprov_map {S : Set Form} {φ ψ : Form} (h : SProv S φ)
    (f : ∀ L : List Form, IPCProv L φ → IPCProv L ψ) : SProv S ψ := by
  obtain ⟨L, hL, hp⟩ := h
  exact ⟨L, hL, f L hp⟩

theorem sprov_map2 {S : Set Form} {φ ψ χ : Form} (h1 : SProv S φ) (h2 : SProv S ψ)
    (f : ∀ L : List Form, IPCProv L φ → IPCProv L ψ → IPCProv L χ) : SProv S χ := by
  obtain ⟨L1, hL1, hp1⟩ := h1
  obtain ⟨L2, hL2, hp2⟩ := h2
  refine ⟨L1 ++ L2, ?_, f _ (ipc_weak hp1 _ ?_) (ipc_weak hp2 _ ?_)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL1 x hx
    · exact hL2 x hx
  · intro x hx
    exact List.mem_append.mpr (Or.inl hx)
  · intro x hx
    exact List.mem_append.mpr (Or.inr hx)

theorem split_insert {A : Form} {S : Set Form} : ∀ L : List Form,
    (∀ x ∈ L, x ∈ insert A S) → ∃ L' : List Form, (∀ x ∈ L', x ∈ S) ∧ ∀ x ∈ L, x ∈ A :: L'
  | [], _ => ⟨[], fun x hx => by simp at hx, fun x hx => by simp at hx⟩
  | y :: L, h => by
    obtain ⟨L', h1, h2⟩ := split_insert L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases Set.mem_insert_iff.mp (h y List.mem_cons_self) with hy | hy
    · refine ⟨L', h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx, hy]; exact List.mem_cons_self
      · exact h2 x hx
    · refine ⟨y :: L', ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact hy
        · exact h1 x hx
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp (h2 x hx) with h3 | h3
          · rw [h3]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)

theorem sprov_deduct {S : Set Form} {A B : Form} (h : SProv (insert A S) B) :
    SProv S (Form.imp A B) := by
  obtain ⟨L, hL, hp⟩ := h
  obtain ⟨L', h1, h2⟩ := split_insert L hL
  exact ⟨L', h1, IPCProv.impI (ipc_weak hp _ h2)⟩

theorem sprov_cut {S : Set Form} {A B : Form} (h1 : SProv S A) (h2 : SProv (insert A S) B) :
    SProv S B :=
  sprov_map2 h1 (sprov_deduct h2) (fun _ a b => IPCProv.impE b a)

/-! Prime theories and the Lindenbaum lemma -/

structure PrimeTh (S : Set Form) : Prop where
  closed : ∀ φ : Form, SProv S φ → φ ∈ S
  cons : Form.bot ∉ S
  prime : ∀ A B : Form, Form.or A B ∈ S → A ∈ S ∨ B ∈ S

theorem chain_list (c : Set (Set Form)) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ L : List Form, (∀ x ∈ L, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ L, x ∈ s
  | [], _ => by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, fun x hx => by simp at hx⟩
  | y :: L, h => by
    obtain ⟨s, hs, hLs⟩ := chain_list c hc hne L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp (h y List.mem_cons_self)
    by_cases hts : t = s
    · rw [hts] at hyt
      refine ⟨s, hs, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact hyt
      · exact hLs x hx
    · rcases hc ht hs hts with h1 | h1
      · refine ⟨s, hs, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact h1 hyt
        · exact hLs x hx
      · refine ⟨t, ht, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact hyt
        · exact h1 (hLs x hx)

theorem lindenbaum {S : Set Form} {B : Form} (h : ¬ SProv S B) :
    ∃ T : Set Form, S ⊆ T ∧ PrimeTh T ∧ B ∉ T := by
  have hchain : ∀ c ⊆ {T : Set Form | S ⊆ T ∧ ¬ SProv T B}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {T : Set Form | S ⊆ T ∧ ¬ SProv T B}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      have hs' : S ⊆ s ∧ ¬ SProv s B := hcF hs
      exact Set.Subset.trans hs'.1 (Set.subset_sUnion_of_mem hs)
    · rintro ⟨L, hL, hp⟩
      obtain ⟨s, hs, hLs⟩ := chain_list c hc hne L hL
      have hs' : S ⊆ s ∧ ¬ SProv s B := hcF hs
      exact hs'.2 ⟨L, hLs, hp⟩
  obtain ⟨M, hSM, hM⟩ := zorn_subset_nonempty _ hchain S ⟨Set.Subset.refl S, h⟩
  have hMF : S ⊆ M ∧ ¬ SProv M B := hM.1
  have hmax : ∀ T : Set Form, ¬ SProv T B → M ⊆ T → T ⊆ M := fun T h2 h3 =>
    hM.2 (show T ∈ {T : Set Form | S ⊆ T ∧ ¬ SProv T B} from
      ⟨Set.Subset.trans hMF.1 h3, h2⟩) h3
  have hext : ∀ φ : Form, φ ∉ M → SProv (insert φ M) B := by
    intro φ hφ
    by_contra hn
    exact hφ (hmax _ hn (Set.subset_insert φ M) (Set.mem_insert φ M))
  refine ⟨M, hSM, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    by_contra hn
    exact hMF.2 (sprov_cut hφ (hext φ hn))
  · intro hb
    exact hMF.2 (sprov_map (sprov_of_mem hb) (fun _ a => IPCProv.botE a))
  · intro A C hAC
    by_contra hn
    have hn' := not_or.mp hn
    have h1 := sprov_deduct (hext A hn'.1)
    have h2 := sprov_deduct (hext C hn'.2)
    exact hMF.2 (sprov_map2 (sprov_of_mem hAC)
      (sprov_map2 h1 h2 (fun _ a b => IPCProv.andI a b))
      (fun _ a b => IPCProv.orE a (IPCProv.impE (ipc_wk1 (IPCProv.andEL b)) ipc_hyp)
        (IPCProv.impE (ipc_wk1 (IPCProv.andER b)) ipc_hyp)))
  · intro hb
    exact hMF.2 (sprov_of_mem hb)

/-! The canonical model and completeness -/

abbrev CW : Type := {S : Set Form // PrimeTh S}

def canon : KripkeModel CW where
  le := fun u v => u.1 ⊆ v.1
  le_refl := fun u => Set.Subset.refl u.1
  le_trans := fun _ _ _ h1 h2 => Set.Subset.trans h1 h2
  val := fun u p => Form.var p ∈ u.1
  val_mono := fun _ _ h _ hp => h hp

theorem truth (ψ : Form) : ∀ w : CW, Forces canon w ψ ↔ ψ ∈ w.1 := by
  induction ψ with
  | var p => intro w; exact Iff.rfl
  | bot => intro w; exact ⟨fun h => False.elim h, fun h => False.elim (w.2.cons h)⟩
  | and A B ihA ihB =>
    intro w
    show Forces canon w A ∧ Forces canon w B ↔ _
    rw [ihA w, ihB w]
    constructor
    · rintro ⟨hA, hB⟩
      exact w.2.closed _ (sprov_map2 (sprov_of_mem hA) (sprov_of_mem hB)
        (fun _ a b => IPCProv.andI a b))
    · intro h
      exact ⟨w.2.closed _ (sprov_map (sprov_of_mem h) (fun _ a => IPCProv.andEL a)),
        w.2.closed _ (sprov_map (sprov_of_mem h) (fun _ a => IPCProv.andER a))⟩
  | or A B ihA ihB =>
    intro w
    show Forces canon w A ∨ Forces canon w B ↔ _
    rw [ihA w, ihB w]
    constructor
    · rintro (h | h)
      · exact w.2.closed _ (sprov_map (sprov_of_mem h) (fun _ a => IPCProv.orIL a))
      · exact w.2.closed _ (sprov_map (sprov_of_mem h) (fun _ a => IPCProv.orIR a))
    · intro h
      exact w.2.prime A B h
  | imp A B ihA ihB =>
    intro w
    show (∀ v : CW, canon.le w v → Forces canon v A → Forces canon v B) ↔ _
    constructor
    · intro h
      by_contra hn
      have h1 : ¬ SProv (insert A w.1) B := fun hp => hn (w.2.closed _ (sprov_deduct hp))
      obtain ⟨T, hT1, hT2, hT3⟩ := lindenbaum h1
      have hwv : canon.le w (⟨T, hT2⟩ : CW) :=
        (show w.1 ⊆ T from fun x hx => hT1 (Set.mem_insert_of_mem _ hx))
      have hAv : Forces canon (⟨T, hT2⟩ : CW) A := (ihA ⟨T, hT2⟩).mpr (hT1 (Set.mem_insert A w.1))
      exact hT3 ((ihB ⟨T, hT2⟩).mp (h ⟨T, hT2⟩ hwv hAv))
    · intro h v hwv hA
      rw [ihA v] at hA
      rw [ihB v]
      have hsub : w.1 ⊆ v.1 := hwv
      exact v.2.closed _ (sprov_map2 (sprov_of_mem (hsub h)) (sprov_of_mem hA)
        (fun _ a b => IPCProv.impE a b))

theorem completeness (Γ : List Form) (φ : Form)
    (H : ∀ (W : Type) (M : KripkeModel W) (w : W), (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ) :
    IPCProv Γ φ := by
  by_contra hn
  have h1 : ¬ SProv {x : Form | x ∈ Γ} φ := by
    rintro ⟨L, hL, hp⟩
    exact hn (ipc_weak hp Γ hL)
  obtain ⟨T, hT1, hT2, hT3⟩ := lindenbaum h1
  have hF := H CW canon ⟨T, hT2⟩
    (fun ψ hψ => (truth ψ ⟨T, hT2⟩).mpr (hT1 (show ψ ∈ {x : Form | x ∈ Γ} from hψ)))
  exact hT3 ((truth φ ⟨T, hT2⟩).mp hF)

/-! Gödel–Gentzen negative translation -/

theorem negTrans_stable (φ : Form) :
    ∀ Γ : List Form, IPCProv Γ (negTrans φ).neg.neg → IPCProv Γ (negTrans φ) := by
  induction φ with
  | var p =>
    intro Γ h
    have h' : IPCProv Γ (Form.var p).neg.neg.neg.neg := h
    exact (ipc_neg3 h' : IPCProv Γ (Form.var p).neg.neg)
  | bot =>
    intro Γ h
    have h' : IPCProv Γ Form.bot.neg.neg := h
    exact (IPCProv.impE h' (IPCProv.impI ipc_hyp) : IPCProv Γ Form.bot)
  | and A B ihA ihB =>
    intro Γ h
    have h' : IPCProv Γ (Form.and (negTrans A) (negTrans B)).neg.neg := h
    exact (IPCProv.andI (ihA Γ (nn_map (X := Form.and (negTrans A) (negTrans B))
      (IPCProv.andEL ipc_hyp) h')) (ihB Γ (nn_map (X := Form.and (negTrans A) (negTrans B))
      (IPCProv.andER ipc_hyp) h')) : IPCProv Γ (Form.and (negTrans A) (negTrans B)))
  | or A B _ _ =>
    intro Γ h
    have h' : IPCProv Γ (Form.and (negTrans A).neg (negTrans B).neg).neg.neg.neg := h
    exact (ipc_neg3 h' : IPCProv Γ (Form.and (negTrans A).neg (negTrans B).neg).neg)
  | imp A B _ ihB =>
    intro Γ h
    have h' : IPCProv Γ (Form.imp (negTrans A) (negTrans B)).neg.neg := h
    exact (IPCProv.impI (ihB _ (nn_impE (ipc_wk1 h') (ipc_nnI ipc_hyp))) :
      IPCProv Γ (Form.imp (negTrans A) (negTrans B)))

theorem negTrans_sound {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) :
    IPCProv (Γ.map negTrans) (negTrans φ) := by
  induction h with
  | ax hA => exact IPCProv.ax (List.mem_map_of_mem hA)
  | @dne Γ A _ ih =>
    have ih' : IPCProv (Γ.map negTrans) (negTrans A).neg.neg := ih
    exact negTrans_stable A _ ih'
  | @andI Γ A B _ _ ih1 ih2 =>
    exact (IPCProv.andI ih1 ih2 : IPCProv (Γ.map negTrans) (Form.and (negTrans A) (negTrans B)))
  | @andEL Γ A B _ ih =>
    have ih' : IPCProv (Γ.map negTrans) (Form.and (negTrans A) (negTrans B)) := ih
    exact IPCProv.andEL ih'
  | @andER Γ A B _ ih =>
    have ih' : IPCProv (Γ.map negTrans) (Form.and (negTrans A) (negTrans B)) := ih
    exact IPCProv.andER ih'
  | @orIL Γ A B _ ih =>
    exact (IPCProv.impI (IPCProv.impE (IPCProv.andEL ipc_hyp) (ipc_wk1 ih)) :
      IPCProv (Γ.map negTrans) (Form.and (negTrans A).neg (negTrans B).neg).neg)
  | @orIR Γ A B _ ih =>
    exact (IPCProv.impI (IPCProv.impE (IPCProv.andER ipc_hyp) (ipc_wk1 ih)) :
      IPCProv (Γ.map negTrans) (Form.and (negTrans A).neg (negTrans B).neg).neg)
  | @orE Γ A B C _ _ _ ih1 ih2 ih3 =>
    have ih1' : IPCProv (Γ.map negTrans) (Form.and (negTrans A).neg (negTrans B).neg).neg := ih1
    have ih2' : IPCProv (negTrans A :: Γ.map negTrans) (negTrans C) := ih2
    have ih3' : IPCProv (negTrans B :: Γ.map negTrans) (negTrans C) := ih3
    exact negTrans_stable C _ (negOrE ih1' ih2' ih3')
  | @impI Γ A B _ ih =>
    have ih' : IPCProv (negTrans A :: Γ.map negTrans) (negTrans B) := ih
    exact (IPCProv.impI ih' : IPCProv (Γ.map negTrans) (Form.imp (negTrans A) (negTrans B)))
  | @impE Γ A B _ _ ih1 ih2 =>
    have ih1' : IPCProv (Γ.map negTrans) (Form.imp (negTrans A) (negTrans B)) := ih1
    exact IPCProv.impE ih1' ih2

/-! Glivenko and equiconsistency -/

theorem cpc_weak {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) :
    ∀ Δ : List Form, (∀ x ∈ Γ, x ∈ Δ) → CPCProv Δ φ := by
  induction h with
  | ax hA => intro Δ hΔ; exact CPCProv.ax (hΔ _ hA)
  | dne _ ih => intro Δ hΔ; exact CPCProv.dne (ih Δ hΔ)
  | andI _ _ ih1 ih2 => intro Δ hΔ; exact CPCProv.andI (ih1 Δ hΔ) (ih2 Δ hΔ)
  | andEL _ ih => intro Δ hΔ; exact CPCProv.andEL (ih Δ hΔ)
  | andER _ ih => intro Δ hΔ; exact CPCProv.andER (ih Δ hΔ)
  | orIL _ ih => intro Δ hΔ; exact CPCProv.orIL (ih Δ hΔ)
  | orIR _ ih => intro Δ hΔ; exact CPCProv.orIR (ih Δ hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hΔ
    exact CPCProv.orE (ih1 Δ hΔ) (ih2 _ (cons_sub hΔ)) (ih3 _ (cons_sub hΔ))
  | impI _ ih => intro Δ hΔ; exact CPCProv.impI (ih _ (cons_sub hΔ))
  | impE _ _ ih1 ih2 => intro Δ hΔ; exact CPCProv.impE (ih1 Δ hΔ) (ih2 Δ hΔ)

theorem ipc_to_cpc {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) : CPCProv Γ φ := by
  induction h with
  | ax hA => exact CPCProv.ax hA
  | botE _ ih =>
    exact CPCProv.dne (CPCProv.impI (cpc_weak ih _ (fun _ hx => List.mem_cons_of_mem _ hx)))
  | andI _ _ ih1 ih2 => exact CPCProv.andI ih1 ih2
  | andEL _ ih => exact CPCProv.andEL ih
  | andER _ ih => exact CPCProv.andER ih
  | orIL _ ih => exact CPCProv.orIL ih
  | orIR _ ih => exact CPCProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact CPCProv.orE ih1 ih2 ih3
  | impI _ ih => exact CPCProv.impI ih
  | impE _ _ ih1 ih2 => exact CPCProv.impE ih1 ih2

theorem glivenko {Γ : List Form} {φ : Form} (h : CPCProv Γ φ) : IPCProv Γ φ.neg.neg := by
  induction h with
  | ax hA => exact ipc_nnI (IPCProv.ax hA)
  | @dne Γ A _ ih => exact ipc_neg3 (X := A.neg) ih
  | @andI Γ A B _ _ ih1 ih2 =>
    have f : IPCProv (A :: Γ) (Form.imp B (Form.and A B)) :=
      IPCProv.impI (IPCProv.andI (ipc_wk1 ipc_hyp) ipc_hyp)
    exact nn_impE (nn_map f ih1) ih2
  | @andEL Γ A B _ ih =>
    exact nn_map (X := Form.and A B) (IPCProv.andEL ipc_hyp) ih
  | @andER Γ A B _ ih =>
    exact nn_map (X := Form.and A B) (IPCProv.andER ipc_hyp) ih
  | @orIL Γ A B _ ih =>
    exact nn_map (X := A) (IPCProv.orIL ipc_hyp) ih
  | @orIR Γ A B _ ih =>
    exact nn_map (X := B) (IPCProv.orIR ipc_hyp) ih
  | @orE Γ A B C _ _ _ ih1 ih2 ih3 =>
    have f : IPCProv (Form.or A B :: Γ) C.neg.neg :=
      IPCProv.orE ipc_hyp (ipc_swap_wk ih2) (ipc_swap_wk ih3)
    exact ipc_neg3 (X := C.neg) (nn_map f ih1)
  | @impI Γ A B _ ih =>
    have notB : IPCProv ((Form.imp A B).neg :: Γ) B.neg :=
      IPCProv.impI (IPCProv.impE (ipc_wk1 ipc_hyp) (IPCProv.impI (ipc_wk1 ipc_hyp)))
    have hAB : IPCProv ((Form.imp A B).neg :: Γ) (Form.imp A B) :=
      IPCProv.impI (IPCProv.botE (IPCProv.impE (ipc_swap_wk ih) (ipc_wk1 notB)))
    exact IPCProv.impI (IPCProv.impE ipc_hyp hAB)
  | impE _ _ ih1 ih2 => exact nn_impE ih1 ih2

theorem glivenko_iff : ∀ φ : Form, CPCProv [] φ ↔ IPCProv [] φ.neg.neg :=
  fun _ => ⟨fun h => glivenko h, fun h => CPCProv.dne (ipc_to_cpc h)⟩

theorem equicons : ∀ Γ : List Form, CPCProv Γ Form.bot ↔ IPCProv Γ Form.bot := by
  intro Γ
  constructor
  · intro h
    have h' : IPCProv Γ Form.bot.neg.neg := glivenko h
    have hb : IPCProv Γ Form.bot.neg := IPCProv.impI ipc_hyp
    exact IPCProv.impE h' hb
  · intro h
    exact ipc_to_cpc h

/-! Friedman translation -/

theorem aTrans_of_A (A : Form) (φ : Form) :
    ∀ Γ : List Form, IPCProv Γ A → IPCProv Γ (aTrans A φ) := by
  induction φ with
  | var p =>
    intro Γ h
    exact (IPCProv.orIR h : IPCProv Γ (Form.or (Form.var p) A))
  | bot => intro Γ h; exact h
  | and B C ihB ihC =>
    intro Γ h
    exact (IPCProv.andI (ihB Γ h) (ihC Γ h) : IPCProv Γ (Form.and (aTrans A B) (aTrans A C)))
  | or B C ihB _ =>
    intro Γ h
    exact (IPCProv.orIL (ihB Γ h) : IPCProv Γ (Form.or (aTrans A B) (aTrans A C)))
  | imp B C _ ihC =>
    intro Γ h
    exact (IPCProv.impI (ihC _ (ipc_wk1 h)) : IPCProv Γ (Form.imp (aTrans A B) (aTrans A C)))

theorem aTrans_sound (A : Form) {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    IPCProv (Γ.map (aTrans A)) (aTrans A φ) := by
  induction h with
  | ax hA => exact IPCProv.ax (List.mem_map_of_mem hA)
  | botE _ ih => exact aTrans_of_A A _ _ ih
  | @andI Γ B C _ _ ih1 ih2 =>
    exact (IPCProv.andI ih1 ih2 : IPCProv (Γ.map (aTrans A)) (Form.and (aTrans A B) (aTrans A C)))
  | @andEL Γ B C _ ih =>
    have ih' : IPCProv (Γ.map (aTrans A)) (Form.and (aTrans A B) (aTrans A C)) := ih
    exact IPCProv.andEL ih'
  | @andER Γ B C _ ih =>
    have ih' : IPCProv (Γ.map (aTrans A)) (Form.and (aTrans A B) (aTrans A C)) := ih
    exact IPCProv.andER ih'
  | @orIL Γ B C _ ih =>
    exact (IPCProv.orIL ih : IPCProv (Γ.map (aTrans A)) (Form.or (aTrans A B) (aTrans A C)))
  | @orIR Γ B C _ ih =>
    exact (IPCProv.orIR ih : IPCProv (Γ.map (aTrans A)) (Form.or (aTrans A B) (aTrans A C)))
  | @orE Γ B C D _ _ _ ih1 ih2 ih3 =>
    have ih1' : IPCProv (Γ.map (aTrans A)) (Form.or (aTrans A B) (aTrans A C)) := ih1
    have ih2' : IPCProv (aTrans A B :: Γ.map (aTrans A)) (aTrans A D) := ih2
    have ih3' : IPCProv (aTrans A C :: Γ.map (aTrans A)) (aTrans A D) := ih3
    exact IPCProv.orE ih1' ih2' ih3'
  | @impI Γ B C _ ih =>
    have ih' : IPCProv (aTrans A B :: Γ.map (aTrans A)) (aTrans A C) := ih
    exact (IPCProv.impI ih' : IPCProv (Γ.map (aTrans A)) (Form.imp (aTrans A B) (aTrans A C)))
  | @impE Γ B C _ _ ih1 ih2 =>
    have ih1' : IPCProv (Γ.map (aTrans A)) (Form.imp (aTrans A B) (aTrans A C)) := ih1
    exact IPCProv.impE ih1' ih2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_448005.main :=
  ⟨fun Γ φ => ⟨fun h _ M w hw => Sol.soundness h M w hw, Sol.completeness Γ φ⟩,
    fun _ _ h => Sol.negTrans_sound h, Sol.glivenko_iff, Sol.equicons,
    fun A _ _ h => Sol.aTrans_sound A h⟩
