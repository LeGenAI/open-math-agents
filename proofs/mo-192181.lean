import OMAStatements.S_mo_192181

namespace Sol

open OMA.S_mo_192181

/-! Derivations from a list of hypotheses, and the deduction theorem -/

inductive Dv (T : ProvTheory) (Γ : List T.Form) : T.Form → Prop
  | hyp {φ : T.Form} : φ ∈ Γ → Dv T Γ φ
  | thm {φ : T.Form} : T.Thm φ → Dv T Γ φ
  | mp {φ ψ : T.Form} : Dv T Γ (T.imp φ ψ) → Dv T Γ φ → Dv T Γ ψ

theorem pId (T : ProvTheory) (φ : T.Form) : T.Thm (T.imp φ φ) :=
  T.mp _ _ (T.mp _ _ (T.axS φ (T.imp φ φ) φ) (T.axK φ (T.imp φ φ))) (T.axK φ φ)

theorem deduct {T : ProvTheory} {Γ : List T.Form} {A B : T.Form} (h : Dv T (A :: Γ) B) :
    Dv T Γ (T.imp A B) := by
  induction h with
  | hyp hm =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Dv.thm (pId T _)
    · exact Dv.mp (Dv.thm (T.axK _ _)) (Dv.hyp hm')
  | thm ht => exact Dv.mp (Dv.thm (T.axK _ _)) (Dv.thm ht)
  | mp _ _ ih1 ih2 => exact Dv.mp (Dv.mp (Dv.thm (T.axS _ _ _)) ih1) ih2

theorem Dv.toThm {T : ProvTheory} {φ : T.Form} (h : Dv T [] φ) : T.Thm φ := by
  induction h with
  | hyp hm => simp at hm
  | thm ht => exact ht
  | mp _ _ ih1 ih2 => exact T.mp _ _ ih1 ih2

theorem Dv.h0 {T : ProvTheory} {Γ : List T.Form} {A : T.Form} : Dv T (A :: Γ) A :=
  Dv.hyp (by simp)

theorem Dv.h1 {T : ProvTheory} {Γ : List T.Form} {A B : T.Form} : Dv T (A :: B :: Γ) B :=
  Dv.hyp (by simp)

theorem Dv.h2 {T : ProvTheory} {Γ : List T.Form} {A B C : T.Form} :
    Dv T (A :: B :: C :: Γ) C :=
  Dv.hyp (by simp)

/-! Propositional lemmas in an arbitrary `ProvTheory` -/

theorem pSyl {T : ProvTheory} {A B C : T.Form} (h1 : T.Thm (T.imp A B))
    (h2 : T.Thm (T.imp B C)) : T.Thm (T.imp A C) := by
  apply Dv.toThm
  apply deduct
  exact Dv.mp (Dv.thm h2) (Dv.mp (Dv.thm h1) Dv.h0)

theorem pEfq (T : ProvTheory) (A : T.Form) : T.Thm (T.imp T.bot A) := by
  apply Dv.toThm
  apply deduct
  refine Dv.mp (Dv.thm (T.axDN A)) ?_
  apply deduct
  exact Dv.h1

theorem pContra {T : ProvTheory} {A B : T.Form} (h : T.Thm (T.imp A B)) :
    T.Thm (T.imp (tNeg T B) (tNeg T A)) := by
  apply Dv.toThm
  apply deduct
  apply deduct
  exact Dv.mp Dv.h1 (Dv.mp (Dv.thm h) Dv.h0)

theorem pAndL (T : ProvTheory) (A B : T.Form) : T.Thm (T.imp (tAnd T A B) A) := by
  apply Dv.toThm
  apply deduct
  refine Dv.mp (Dv.thm (T.axDN A)) ?_
  apply deduct
  refine Dv.mp Dv.h1 ?_
  apply deduct
  apply deduct
  exact Dv.mp Dv.h2 Dv.h1

theorem pAndR (T : ProvTheory) (A B : T.Form) : T.Thm (T.imp (tAnd T A B) B) := by
  apply Dv.toThm
  apply deduct
  refine Dv.mp (Dv.thm (T.axDN B)) ?_
  apply deduct
  refine Dv.mp Dv.h1 ?_
  apply deduct
  exact Dv.h1

theorem pAndI (T : ProvTheory) (A B : T.Form) :
    T.Thm (T.imp A (T.imp B (tAnd T A B))) := by
  apply Dv.toThm
  apply deduct
  apply deduct
  apply deduct
  exact Dv.mp (Dv.mp Dv.h0 Dv.h2) Dv.h1

theorem pNotAndNeg (T : ProvTheory) (A : T.Form) :
    T.Thm (tNeg T (tAnd T A (tNeg T A))) := by
  apply Dv.toThm
  apply deduct
  exact Dv.mp (Dv.mp (Dv.thm (pAndR T A (tNeg T A))) Dv.h0)
    (Dv.mp (Dv.thm (pAndL T A (tNeg T A))) Dv.h0)

theorem pIffMp {T : ProvTheory} {A B : T.Form} (h : T.Thm (tIff T A B)) :
    T.Thm (T.imp A B) :=
  T.mp _ _ (pAndL T (T.imp A B) (T.imp B A)) h

theorem pIffMpr {T : ProvTheory} {A B : T.Form} (h : T.Thm (tIff T A B)) :
    T.Thm (T.imp B A) :=
  T.mp _ _ (pAndR T (T.imp A B) (T.imp B A)) h

theorem pIffI {T : ProvTheory} {A B : T.Form} (h1 : T.Thm (T.imp A B))
    (h2 : T.Thm (T.imp B A)) : T.Thm (tIff T A B) :=
  T.mp _ _ (T.mp _ _ (pAndI T (T.imp A B) (T.imp B A)) h1) h2

theorem boxMono {T : ProvTheory} (h1 : HBL1 T) (h2 : HBL2 T) {A B : T.Form}
    (h : T.Thm (T.imp A B)) : T.Thm (T.imp (T.Box A) (T.Box B)) :=
  T.mp _ _ (h2 A B) (h1 _ h)

/-! Loeb and the second incompleteness theorem -/

theorem lob (T : ProvTheory) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) (ψ : T.Form) (hψ : T.Thm (T.imp (T.Box ψ) ψ)) : T.Thm ψ := by
  obtain ⟨δ, hδ⟩ := hd ψ
  have e1 : T.Thm (T.imp δ (T.imp (T.Box δ) ψ)) := pIffMp hδ
  have e2 : T.Thm (T.imp (T.imp (T.Box δ) ψ) δ) := pIffMpr hδ
  have e5 : T.Thm (T.imp (T.Box δ) (T.imp (T.Box (T.Box δ)) (T.Box ψ))) :=
    pSyl (boxMono h1 h2 e1) (h2 (T.Box δ) ψ)
  have e6 : T.Thm (T.imp (T.Box δ) (T.Box ψ)) :=
    T.mp _ _ (T.mp _ _ (T.axS (T.Box δ) (T.Box (T.Box δ)) (T.Box ψ)) e5) (h3 δ)
  have e7 : T.Thm (T.imp (T.Box δ) ψ) := pSyl e6 hψ
  have e8 : T.Thm δ := T.mp _ _ e2 e7
  exact T.mp _ _ e7 (h1 _ e8)

theorem g2 (T : ProvTheory) (hc : Consistent T) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) : ¬ T.Thm (tNeg T (T.Box T.bot)) :=
  fun hn => hc (lob T h1 h2 h3 hd T.bot hn)

theorem diag (T : ProvTheory) (hc : Consistent T) (hn : T.Thm (tNeg T (T.Box T.bot))) :
    ¬ HBL1 T ∨ ¬ HBL2 T ∨ ¬ HBL3 T ∨ ¬ HasNegBoxDiag T := by
  rcases Classical.em (HBL1 T) with a | a
  · rcases Classical.em (HBL2 T) with b | b
    · rcases Classical.em (HBL3 T) with c | c
      · rcases Classical.em (HasNegBoxDiag T) with d | d
        · exact absurd hn (g2 T hc a b c d)
        · exact Or.inr (Or.inr (Or.inr d))
      · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

/-! The guarded predicate -/

theorem guarded (T : ProvTheory) (hc : Consistent T) (h1 : HBL1 T) (h2 : HBL2 T)
    (h3 : HBL3 T) (hd : HasNegBoxDiag T) :
    T.Thm (tNeg (guardedTheory T) ((guardedTheory T).Box (guardedTheory T).bot)) ∧
      HBL2 (guardedTheory T) ∧ ¬ HBL1 (guardedTheory T) := by
  refine ⟨?_, ?_, ?_⟩
  · have hx : T.Thm (tNeg T (tAnd T (T.Box T.bot) (tNeg T (T.Box T.bot)))) :=
      pNotAndNeg T (T.Box T.bot)
    exact hx
  · intro φ ψ
    show T.Thm (T.imp (tAnd T (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
      (T.imp (tAnd T (T.Box φ) (tNeg T (T.Box T.bot)))
        (tAnd T (T.Box ψ) (tNeg T (T.Box T.bot)))))
    apply Dv.toThm
    apply deduct
    apply deduct
    exact Dv.mp (Dv.mp (Dv.thm (pAndI T _ _))
      (Dv.mp (Dv.mp (Dv.thm (h2 φ ψ)) (Dv.mp (Dv.thm (pAndL T _ _)) Dv.h1))
        (Dv.mp (Dv.thm (pAndL T _ _)) Dv.h0)))
      (Dv.mp (Dv.thm (pAndR T _ _)) Dv.h0)
  · intro hG
    have hx : T.Thm (tAnd T (T.Box (T.imp T.bot T.bot)) (tNeg T (T.Box T.bot))) :=
      hG (T.imp T.bot T.bot) (pId T T.bot)
    exact g2 T hc h1 h2 h3 hd
      (T.mp _ _ (pAndR T (T.Box (T.imp T.bot T.bot)) (tNeg T (T.Box T.bot))) hx)

/-! GL -/

theorem four_of_lob (T : ProvTheory) (h1 : HBL1 T) (h2 : HBL2 T)
    (hl : ∀ ψ : T.Form, T.Thm (T.imp (T.Box (T.imp (T.Box ψ) ψ)) (T.Box ψ)))
    (φ : T.Form) : T.Thm (T.imp (T.Box φ) (T.Box (T.Box φ))) := by
  have b : T.Thm (T.imp (T.Box (tAnd T φ (T.Box φ))) (T.Box (T.Box φ))) :=
    boxMono h1 h2 (pAndR T φ (T.Box φ))
  have c : T.Thm (T.imp (T.Box (tAnd T φ (T.Box φ))) (T.Box φ)) :=
    boxMono h1 h2 (pAndL T φ (T.Box φ))
  have d : T.Thm (T.imp φ (T.imp (T.Box (tAnd T φ (T.Box φ))) (tAnd T φ (T.Box φ)))) := by
    apply Dv.toThm
    apply deduct
    apply deduct
    exact Dv.mp (Dv.mp (Dv.thm (pAndI T φ (T.Box φ))) Dv.h1) (Dv.mp (Dv.thm c) Dv.h0)
  exact pSyl (pSyl (boxMono h1 h2 d) (hl _)) b

def GLT : ProvTheory where
  Form := ModalForm
  bot := ModalForm.bot
  imp := ModalForm.imp
  Box := ModalForm.box
  Thm := GLProof
  axK := GLProof.axK
  axS := GLProof.axS
  axDN := GLProof.axDN
  mp := fun _ _ h1 h2 => GLProof.mp h1 h2

theorem glt_h1 : HBL1 GLT := fun _ h => GLProof.nec h

theorem glt_h2 : HBL2 GLT := fun a b => GLProof.axDist a b

theorem gl_four (φ : ModalForm) : GLProof (.imp (.box φ) (.box (.box φ))) := by
  have h : GLT.Thm (GLT.imp (GLT.Box φ) (GLT.Box (GLT.Box φ))) :=
    four_of_lob GLT glt_h1 glt_h2 (fun a => GLProof.axLob a) φ
  exact h

theorem gl_fix : GLProof (mIff mCon (mNeg (.box mCon))) := by
  have a : GLT.Thm (GLT.imp (GLT.Box (tNeg GLT (GLT.Box GLT.bot))) (GLT.Box GLT.bot)) :=
    GLProof.axLob ModalForm.bot
  have b : GLT.Thm (GLT.imp (GLT.Box GLT.bot) (GLT.Box (tNeg GLT (GLT.Box GLT.bot)))) :=
    boxMono glt_h1 glt_h2 (pEfq GLT _)
  have c : GLT.Thm (tIff GLT (tNeg GLT (GLT.Box GLT.bot))
      (tNeg GLT (GLT.Box (tNeg GLT (GLT.Box GLT.bot))))) :=
    pIffI (pContra a) (pContra b)
  exact c

theorem gl_sound (F : KripkeFrame) (hF : IsGLFrame F) {φ : ModalForm} (h : GLProof φ) :
    ValidInFrame F φ := by
  obtain ⟨htr, hwf⟩ := hF
  induction h with
  | axK φ ψ => exact fun V w a _ => a
  | axS φ ψ χ => exact fun V w a b c => a c (b c)
  | axDN φ => exact fun V w a => Classical.byContradiction a
  | axDist φ ψ => exact fun V w a b u hu => a u hu (b u hu)
  | axLob φ =>
    exact fun V w hw u =>
      WellFounded.induction hwf (C := fun u => F.Rel w u → Forces F V u φ) u
        (fun x ih hwx => hw x hwx (fun y hxy => ih y hxy (htr w x y hwx hxy)))
  | mp _ _ ih1 ih2 => exact fun V w => ih1 V w (ih2 V w)
  | nec _ ih => exact fun V w u _ => ih V u

def chain2 : KripkeFrame where
  World := Bool
  Rel := fun x y => x = false ∧ y = true

theorem chain2_acc_true : Acc (fun x y : Bool => y = false ∧ x = true) true :=
  Acc.intro true (fun _ hy => absurd hy.1 (by decide))

theorem chain2_wf : WellFounded (fun x y : Bool => y = false ∧ x = true) := by
  refine ⟨fun a => ?_⟩
  cases a
  · exact Acc.intro false (fun y hy => by
      obtain ⟨-, rfl⟩ := hy
      exact chain2_acc_true)
  · exact chain2_acc_true

theorem chain2_gl : IsGLFrame chain2 :=
  ⟨fun _ _ _ hxy hyz => ⟨hxy.1, hyz.2⟩, chain2_wf⟩

theorem not_gl_bot : ¬ GLProof ModalForm.bot := fun h =>
  gl_sound chain2 chain2_gl h (fun _ _ => False) true

theorem not_gl_con : ¬ GLProof mCon := fun h =>
  gl_sound chain2 chain2_gl h (fun _ _ => False) true (fun _ hu => absurd hu.1 (by decide))

theorem not_gl_boxbot : ¬ GLProof (ModalForm.box ModalForm.bot) := fun h =>
  gl_sound chain2 chain2_gl h (fun _ _ => False) false true ⟨rfl, rfl⟩

/-! Sharpness models: predicates on a two-point set -/

def bm (B : (Bool → Prop) → Bool → Prop) : ProvTheory where
  Form := Bool → Prop
  bot := fun _ => False
  imp := fun φ ψ w => φ w → ψ w
  Box := B
  Thm := fun φ => ∀ w, φ w
  axK := fun _ _ _ a _ => a
  axS := fun _ _ _ _ a b c => a c (b c)
  axDN := fun _ _ a => Classical.byContradiction a
  mp := fun _ _ h1 h2 w => h1 w (h2 w)

theorem bm_cons (B : (Bool → Prop) → Bool → Prop) : Consistent (bm B) := fun h => h true

theorem sharp1 : ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
    HBL2 T ∧ ¬ HBL1 T := by
  refine ⟨bm (fun _ _ => False), bm_cons _, ?_, ?_, ?_⟩
  · intro w h
    exact h
  · intro φ ψ w h _
    exact h
  · intro h
    exact h (fun _ => True) (fun _ => trivial) true

theorem sharp2 : ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
    HBL1 T ∧ HBL3 T ∧ ¬ HBL2 T := by
  refine ⟨bm (fun φ _ => ∃ w, φ w), bm_cons _, ?_, ?_, ?_, ?_⟩
  · intro w h
    obtain ⟨_, hf⟩ := h
    exact False.elim hf
  · intro φ h w
    exact ⟨true, h true⟩
  · intro φ w h
    exact ⟨true, h⟩
  · intro h
    obtain ⟨_, hf⟩ := h (fun w => w = true) (fun _ => False) true
      ⟨false, (by decide : ¬ (false = true))⟩ ⟨true, rfl⟩
    exact False.elim hf

theorem sharp3 : ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
    HBL1 T ∧ HBL2 T ∧ ¬ HBL3 T := by
  refine ⟨bm (fun φ w => φ (!w)), bm_cons _, ?_, ?_, ?_, ?_⟩
  · intro w h
    exact h
  · intro φ h w
    exact h (!w)
  · intro φ ψ w a b
    exact a b
  · intro h
    have e : (!(!false)) = true := h (fun w => w = true) false rfl
    exact absurd e (by decide)

theorem sharp4 : ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
    HBL1 T ∧ HBL2 T ∧ HBL3 T ∧ ¬ HasNegBoxDiag T := by
  refine ⟨bm (fun φ => φ), bm_cons _, ?_, ?_, ?_, ?_, ?_⟩
  · intro w h
    exact h
  · intro φ h
    exact h
  · intro φ ψ w a
    exact a
  · intro φ w a
    exact a
  · intro h
    obtain ⟨δ, hδ⟩ := h (fun _ => False)
    apply hδ true
    intro h1 h2
    rcases Classical.em (δ true) with hd | hd
    · exact h1 hd hd
    · exact hd (h2 hd)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  refine ⟨fun T h1 h2 h3 hd ψ hψ => Sol.lob T h1 h2 h3 hd ψ hψ,
    fun T hc h1 h2 h3 hd => Sol.g2 T hc h1 h2 h3 hd,
    fun T hc hn => Sol.diag T hc hn,
    fun φ => Sol.gl_four φ,
    Sol.gl_fix,
    fun F hF φ h => Sol.gl_sound F hF h,
    ⟨Sol.not_gl_bot, Sol.not_gl_con, Sol.not_gl_boxbot⟩,
    fun T hc h1 h2 h3 hd => Sol.guarded T hc h1 h2 h3 hd,
    Sol.sharp1, Sol.sharp2, Sol.sharp3, Sol.sharp4⟩
