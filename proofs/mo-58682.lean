import OMAStatements.S_mo_58682

namespace HeytingLogicProof

open OMA.S_mo_58682

private theorem truth_eq (p : Prop) : p = True ↔ p :=
  ⟨fun h => h.mpr True.intro, fun hp => propext ⟨fun _ => True.intro, fun _ => hp⟩⟩

private theorem falsity_eq (p : Prop) : p = False ↔ ¬ p :=
  ⟨fun h => h.mp, fun hp => propext ⟨hp, False.elim⟩⟩

private theorem eq_bot_of_le (H : CompleteHeytingAlg) {x : H.carrier}
    (h : H.le x H.bot) : x = H.bot :=
  H.le_antisymm h (H.bot_le x)

private theorem bot_himp (H : CompleteHeytingAlg) (y : H.carrier) :
    H.himp H.bot y = H.top := by
  apply H.le_antisymm (H.le_top _)
  exact (H.himp_spec H.top H.bot y).1
    (H.le_trans (H.inf_le_right H.top H.bot) (H.bot_le y))

private theorem top_himp (H : CompleteHeytingAlg) (y : H.carrier) :
    H.himp H.top y = y := by
  apply H.le_antisymm
  · have h := (H.himp_spec (H.himp H.top y) H.top y).2 (H.le_refl _)
    exact H.le_trans (H.le_inf (H.le_refl _) (H.le_top _)) h
  · exact (H.himp_spec y H.top y).1 (H.inf_le_left y H.top)

private theorem embed_true (H : CompleteHeytingAlg) : canonEmbed H True = H.top := by
  unfold canonEmbed
  apply H.le_antisymm (H.le_top _)
  exact H.le_sSup (S := fun x => x = H.top ∧ True = twoCHA.top) ⟨rfl, rfl⟩

private theorem embed_false (H : CompleteHeytingAlg) : canonEmbed H False = H.bot := by
  unfold canonEmbed
  apply eq_bot_of_le H
  apply H.sSup_le
  intro x hx
  exact (hx.2.mpr True.intro).elim

private theorem le_embed_iff (H : CompleteHeytingAlg) (p : Prop) (x : H.carrier) :
    H.le x (canonEmbed H p) ↔ (x ≠ H.bot → p) := by
  classical
  by_cases hp : p
  · rw [(truth_eq p).2 hp, embed_true]
    exact ⟨fun _ _ => True.intro, fun _ => H.le_top x⟩
  · rw [(falsity_eq p).2 hp, embed_false]
    constructor
    · intro h hne
      exact hne (eq_bot_of_le H h)
    · intro h
      by_cases hx : x = H.bot
      · rw [hx]
        exact H.le_refl _
      · exact (h hx).elim

private theorem embed_le_iff (H : CompleteHeytingAlg) (p : Prop) (x : H.carrier) :
    H.le (canonEmbed H p) x ↔ (p → x = H.top) := by
  classical
  by_cases hp : p
  · rw [(truth_eq p).2 hp, embed_true]
    constructor
    · intro h _
      exact H.le_antisymm (H.le_top x) h
    · intro h
      rw [h True.intro]
      exact H.le_refl _
  · rw [(falsity_eq p).2 hp, embed_false]
    exact ⟨fun _ hf => hf.elim, fun _ => H.bot_le x⟩

private theorem embed_eq_top (H : CompleteHeytingAlg) (hn : H.Nontrivial) (p : Prop) :
    canonEmbed H p = H.top ↔ p := by
  constructor
  · intro h
    have hle : H.le H.top (canonEmbed H p) := by
      rw [h]
      exact H.le_refl _
    exact (le_embed_iff H p H.top).1 hle (fun hb => hn hb.symm)
  · intro hp
    rw [(truth_eq p).2 hp, embed_true]

private theorem embed_mono (H : CompleteHeytingAlg) {p q : Prop} (h : p → q) :
    H.le (canonEmbed H p) (canonEmbed H q) :=
  (le_embed_iff H q _).2 fun hx => h ((le_embed_iff H p _).1 (H.le_refl _) hx)

private theorem embed_himp (H : CompleteHeytingAlg) (p q : Prop) :
    canonEmbed H (p → q) = H.himp (canonEmbed H p) (canonEmbed H q) := by
  rcases Classical.em p with hp | hp
  · have h : (p → q) = q := propext ⟨fun h => h hp, fun h _ => h⟩
    rw [h, (truth_eq p).2 hp, embed_true, top_himp]
  · have h : (p → q) = True := (truth_eq _).2 (fun h => (hp h).elim)
    rw [h, (falsity_eq p).2 hp, embed_true, embed_false, bot_himp]

private noncomputable def embedHom (H : CompleteHeytingAlg) : CHAHom twoCHA H where
  toFun := canonEmbed H
  map_bot := embed_false H
  map_top := embed_true H
  map_inf p q := by
    change canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q)
    apply H.le_antisymm
    · exact H.le_inf (embed_mono H And.left) (embed_mono H And.right)
    · apply (le_embed_iff H (p ∧ q) _).2
      intro hx
      exact ⟨(le_embed_iff H p _).1 (H.inf_le_left _ _) hx,
        (le_embed_iff H q _).1 (H.inf_le_right _ _) hx⟩
  map_sup p q := by
    change canonEmbed H (p ∨ q) = H.sup (canonEmbed H p) (canonEmbed H q)
    apply H.le_antisymm
    · apply (embed_le_iff H (p ∨ q) _).2
      intro h
      rcases h with hp | hq
      · exact (embed_le_iff H p _).1 (H.le_sup_left _ _) hp
      · exact (embed_le_iff H q _).1 (H.le_sup_right _ _) hq
    · exact H.sup_le (embed_mono H Or.inl) (embed_mono H Or.inr)
  map_himp := embed_himp H
  map_sInf S := by
    change canonEmbed H (∀ p : Prop, S p → p) =
      H.sInf (fun y => ∃ p : Prop, S p ∧ canonEmbed H p = y)
    apply H.le_antisymm
    · apply H.le_sInf
      intro y hy
      rcases hy with ⟨p, hp, rfl⟩
      exact embed_mono H (fun h => h p hp)
    · apply (le_embed_iff H _ _).2
      intro hx p hp
      have hle := H.sInf_le (S := fun y => ∃ q : Prop, S q ∧ canonEmbed H q = y)
        (x := canonEmbed H p) ⟨p, hp, rfl⟩
      exact (le_embed_iff H p _).1 hle hx
  map_sSup S := by
    change canonEmbed H (∃ p : Prop, S p ∧ p) =
      H.sSup (fun y => ∃ p : Prop, S p ∧ canonEmbed H p = y)
    apply H.le_antisymm
    · apply (embed_le_iff H _ _).2
      intro h
      rcases h with ⟨p, hp, htrue⟩
      have hle := H.le_sSup (S := fun y => ∃ q : Prop, S q ∧ canonEmbed H q = y)
        (x := canonEmbed H p) ⟨p, hp, rfl⟩
      exact (embed_le_iff H p _).1 hle htrue
    · apply H.sSup_le
      intro y hy
      rcases hy with ⟨p, hp, rfl⟩
      exact embed_mono H (fun h => ⟨p, hp, h⟩)

private theorem inf_eq_bot_cases (H : CompleteHeytingAlg) (hp : H.BotCompletelyMeetPrime)
    {x y : H.carrier} (h : H.inf x y = H.bot) : x = H.bot ∨ y = H.bot := by
  let S : H.carrier → Prop := fun z => z = x ∨ z = y
  have hs : H.sInf S = H.inf x y := by
    apply H.le_antisymm
    · exact H.le_inf (H.sInf_le (S := S) (Or.inl rfl)) (H.sInf_le (S := S) (Or.inr rfl))
    · apply H.le_sInf
      intro z hz
      change z = x ∨ z = y at hz
      rcases hz with rfl | rfl
      · exact H.inf_le_left _ _
      · exact H.inf_le_right _ _
  have hb : H.bot = x ∨ H.bot = y := hp S (hs.trans h)
  exact hb.elim (fun hx => Or.inl hx.symm) (fun hy => Or.inr hy.symm)

private noncomputable def supportHom (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) : CHAHom H twoCHA where
  toFun x := x ≠ H.bot
  map_bot := (falsity_eq _).2 (fun h => h rfl)
  map_top := (truth_eq _).2 (fun h => hn h.symm)
  map_inf x y := by
    change (H.inf x y ≠ H.bot) = (x ≠ H.bot ∧ y ≠ H.bot)
    apply propext
    constructor
    · intro h
      constructor
      · intro hx
        apply h
        apply eq_bot_of_le H
        rw [← hx]
        exact H.inf_le_left x y
      · intro hy
        apply h
        apply eq_bot_of_le H
        rw [← hy]
        exact H.inf_le_right x y
    · intro h hb
      exact (inf_eq_bot_cases H hp hb).elim h.1 h.2
  map_sup x y := by
    change (H.sup x y ≠ H.bot) = (x ≠ H.bot ∨ y ≠ H.bot)
    apply propext
    constructor
    · intro h
      classical
      by_cases hx : x = H.bot
      · by_cases hy : y = H.bot
        · have hle : H.le (H.sup x y) H.bot := by
            rw [hx, hy]
            exact H.sup_le (H.le_refl _) (H.le_refl _)
          exact (h (eq_bot_of_le H hle)).elim
        · exact Or.inr hy
      · exact Or.inl hx
    · intro h hb
      rcases h with hx | hy
      · apply hx
        apply eq_bot_of_le H
        rw [← hb]
        exact H.le_sup_left x y
      · apply hy
        apply eq_bot_of_le H
        rw [← hb]
        exact H.le_sup_right x y
  map_himp x y := by
    change (H.himp x y ≠ H.bot) = ((x ≠ H.bot) → (y ≠ H.bot))
    apply propext
    constructor
    · intro hi hx hy
      have hle : H.le (H.inf (H.himp x y) x) H.bot := by
        rw [← hy]
        exact (H.himp_spec (H.himp x y) x y).2 (H.le_refl _)
      exact (inf_eq_bot_cases H hp (eq_bot_of_le H hle)).elim hi hx
    · intro h hi
      classical
      by_cases hx : x = H.bot
      · rw [hx, bot_himp] at hi
        exact hn hi.symm
      · have hy := (H.himp_spec y x y).1 (H.inf_le_left y x)
        rw [hi] at hy
        exact h hx (eq_bot_of_le H hy)
  map_sInf S := by
    change (H.sInf S ≠ H.bot) =
      (∀ p : Prop, (∃ x, S x ∧ (x ≠ H.bot) = p) → p)
    apply propext
    constructor
    · intro h p hp'
      rcases hp' with ⟨x, hx, rfl⟩
      intro hb
      have hle := H.sInf_le hx
      rw [hb] at hle
      exact h (eq_bot_of_le H hle)
    · intro h hb
      exact h (H.bot ≠ H.bot) ⟨H.bot, hp S hb, rfl⟩ rfl
  map_sSup S := by
    change (H.sSup S ≠ H.bot) =
      (∃ p : Prop, (∃ x, S x ∧ (x ≠ H.bot) = p) ∧ p)
    apply propext
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn'
      apply h
      apply eq_bot_of_le H
      apply H.sSup_le
      intro x hx
      classical
      by_cases hb : x = H.bot
      · rw [hb]
        exact H.le_refl _
      · exact (hn' ⟨x ≠ H.bot, ⟨x, hx, rfl⟩, hb⟩).elim
    · intro h hb
      rcases h with ⟨p, ⟨x, hx, rfl⟩, hn'⟩
      have hle := H.le_sSup hx
      rw [hb] at hle
      exact hn' (eq_bot_of_le H hle)

private theorem hom_mono {H K : CompleteHeytingAlg} (f : CHAHom H K)
    {x y : H.carrier} (h : H.le x y) : K.le (f.toFun x) (f.toFun y) := by
  have he : H.inf x y = x :=
    H.le_antisymm (H.inf_le_left x y) (H.le_inf (H.le_refl x) h)
  have hm := f.map_inf x y
  rw [he] at hm
  rw [hm]
  exact K.inf_le_right _ _

private def relabel {H K : CompleteHeytingAlg} {Sig : Signature}
    (f : H.carrier → K.carrier) (M : HModel H Sig) : HModel K Sig where
  carrier := M.carrier
  funcInterp := M.funcInterp
  relInterp r args := f (M.relInterp r args)

private def relabelFunctor {H K : CompleteHeytingAlg} (f : CHAHom H K)
    (Sig : Signature) : ModelFunctor H K Sig where
  obj := relabel f.toFun
  map h :=
    { toFun := h.toFun
      map_func := h.map_func
      map_rel := fun r args => hom_mono f (h.map_rel r args) }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem eval_relabel_term {H K : CompleteHeytingAlg} {Sig : Signature}
    (f : H.carrier → K.carrier) (M : HModel H Sig) {n : Nat}
    (ρ : Fin n → M.carrier) (t : Term Sig n) :
    evalTerm (relabel f M) ρ t = evalTerm M ρ t := by
  induction t with
  | var i => simp only [evalTerm] <;> rfl
  | func g args ih =>
    simp only [evalTerm, ih] <;> rfl

private theorem image_values {A X Y : Type} (f : X → Y) (g : A → X) (g' : A → Y)
    (hg : ∀ a, g' a = f (g a)) :
    (fun y => ∃ a, g' a = y) =
      (fun y => ∃ x, (∃ a, g a = x) ∧ f x = y) := by
  funext y
  apply propext
  constructor
  · intro h
    rcases h with ⟨a, ha⟩
    exact ⟨g a, ⟨a, rfl⟩, (hg a).symm.trans ha⟩
  · intro h
    rcases h with ⟨x, ⟨a, rfl⟩, ha⟩
    exact ⟨a, (hg a).trans ha⟩

private theorem eval_relabel_formula {H K : CompleteHeytingAlg} {Sig : Signature}
    (f : CHAHom H K) (M : HModel H Sig) {n : Nat} (ρ : Fin n → M.carrier)
    (φ : Formula Sig n) :
    evalFormula (relabel f.toFun M) ρ φ = f.toFun (evalFormula M ρ φ) := by
  induction φ with
  | bot => simpa only [evalFormula] using f.map_bot.symm
  | top => simpa only [evalFormula] using f.map_top.symm
  | rel r args =>
    simp only [evalFormula, eval_relabel_term] <;> rfl
  | and φ ψ ihφ ihψ => simp only [evalFormula, ihφ, ihψ, f.map_inf]
  | or φ ψ ihφ ihψ => simp only [evalFormula, ihφ, ihψ, f.map_sup]
  | imp φ ψ ihφ ihψ => simp only [evalFormula, ihφ, ihψ, f.map_himp]
  | all φ ih =>
    simp only [evalFormula, f.map_sInf]
    exact congrArg K.sInf (image_values f.toFun
      (fun a : M.carrier => evalFormula M (extendEnv ρ a) φ)
      (fun a : M.carrier => evalFormula (relabel f.toFun M) (extendEnv ρ a) φ)
      (fun a => ih (extendEnv ρ a)))
  | ex φ ih =>
    simp only [evalFormula, f.map_sSup]
    exact congrArg K.sSup (image_values f.toFun
      (fun a : M.carrier => evalFormula M (extendEnv ρ a) φ)
      (fun a : M.carrier => evalFormula (relabel f.toFun M) (extendEnv ρ a) φ)
      (fun a => ih (extendEnv ρ a)))

private theorem relabel_satisfies {H K : CompleteHeytingAlg} {Sig : Signature}
    (f : CHAHom H K) {M : HModel H Sig} {φ : Sentence Sig} (h : satisfies M φ) :
    satisfies (relabel f.toFun M) φ := by
  unfold satisfies at h ⊢
  exact (eval_relabel_formula f M Fin.elim0 φ).trans
    ((congrArg f.toFun h).trans f.map_top)

private theorem dneg_eq_top (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) (x : H.carrier) :
    H.himp (H.himp x H.bot) H.bot = H.top ↔ x ≠ H.bot := by
  constructor
  · intro h hx
    rw [hx, bot_himp, top_himp] at h
    exact hn h
  · intro hx
    have h := (H.himp_spec (H.himp x H.bot) x H.bot).2 (H.le_refl _)
    rcases inf_eq_bot_cases H hp (eq_bot_of_le H h) with hneg | hb
    · rw [hneg, bot_himp]
    · exact (hx hb).elim

private theorem satisfies_embed (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    {Sig : Signature} (M : HModel twoCHA Sig) (φ : Sentence Sig) :
    satisfies ((relabelFunctor (embedHom H) Sig).obj M) φ ↔ satisfies M φ := by
  have he := eval_relabel_formula (embedHom H) M Fin.elim0 φ
  have hv : canonEmbed H (evalFormula M Fin.elim0 φ) = H.top ↔ satisfies M φ :=
    (embed_eq_top H hn _).trans (truth_eq _).symm
  exact ⟨fun h => hv.1 (he.symm.trans h), fun h => he.trans (hv.2 h)⟩

private theorem satisfies_support (H : CompleteHeytingAlg) (hn : H.Nontrivial)
    (hp : H.BotCompletelyMeetPrime) {Sig : Signature} (M : HModel H Sig) (φ : Sentence Sig) :
    satisfies ((relabelFunctor (supportHom H hn hp) Sig).obj M) φ ↔ satisfies M φ.dneg := by
  have he := eval_relabel_formula (supportHom H hn hp) M Fin.elim0 φ
  have hd : (evalFormula M Fin.elim0 φ ≠ H.bot) ↔ satisfies M φ.dneg := by
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula]
    exact (dneg_eq_top H hn hp _).symm
  have hv : (supportHom H hn hp).toFun (evalFormula M Fin.elim0 φ) = twoCHA.top ↔
      satisfies M φ.dneg :=
    (truth_eq _).trans hd
  exact ⟨fun h => hv.1 (he.symm.trans h), fun h => he.trans (hv.2 h)⟩

private noncomputable def leftMorphism (H : CompleteHeytingAlg) (Sig : Signature)
    (hn : H.Nontrivial) : LogSysMorphism H twoCHA Sig where
  modF := relabelFunctor (embedHom H) Sig
  logF := id
  logF_mono {φ ψ} h M hM :=
    (satisfies_embed H hn M ψ).1 (h _ ((satisfies_embed H hn M φ).2 hM))
  sat_compat M φ := (satisfies_embed H hn M φ).symm

private noncomputable def rightMorphism (H : CompleteHeytingAlg) (Sig : Signature)
    (hn : H.Nontrivial) (hp : H.BotCompletelyMeetPrime) : LogSysMorphism twoCHA H Sig where
  modF := relabelFunctor (supportHom H hn hp) Sig
  logF := Formula.dneg
  logF_mono {φ ψ} h M hM :=
    (satisfies_support H hn hp M ψ).1 (h _ ((satisfies_support H hn hp M φ).2 hM))
  sat_compat M φ := (satisfies_support H hn hp M φ).symm

private noncomputable def modelUnit (H : CompleteHeytingAlg) (Sig : Signature)
    (hn : H.Nontrivial) (hp : H.BotCompletelyMeetPrime) (M : HModel H Sig) :
    HModelHom M ((leftMorphism H Sig hn).modF.obj ((rightMorphism H Sig hn hp).modF.obj M)) where
  toFun := id
  map_func _ _ := rfl
  map_rel r args := by
    change H.le (M.relInterp r args) (canonEmbed H (M.relInterp r args ≠ H.bot))
    exact (le_embed_iff H _ _).2 id

private noncomputable def modelCounit (H : CompleteHeytingAlg) (Sig : Signature)
    (hn : H.Nontrivial) (hp : H.BotCompletelyMeetPrime) (N : HModel twoCHA Sig) :
    HModelHom ((rightMorphism H Sig hn hp).modF.obj ((leftMorphism H Sig hn).modF.obj N)) N where
  toFun := id
  map_func _ _ := rfl
  map_rel r args := by
    change (canonEmbed H (N.relInterp r args) ≠ H.bot) → N.relInterp r args
    exact (le_embed_iff H _ _).1 (H.le_refl _)

private noncomputable def exactAdjunction (H : CompleteHeytingAlg) (Sig : Signature)
    (hn : H.Nontrivial) (hp : H.BotCompletelyMeetPrime) :
    LogSysAdjunction (leftMorphism H Sig hn) (rightMorphism H Sig hn hp) where
  etaMod := modelUnit H Sig hn hp
  etaMod_nat _ := rfl
  epsMod := modelCounit H Sig hn hp
  epsMod_nat _ := rfl
  triangle_left_mod _ := rfl
  triangle_right_mod _ := rfl
  etaLog φ M hM := by
    change evalFormula M Fin.elim0 φ = H.top at hM
    change satisfies M φ.dneg
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula]
    apply (dneg_eq_top H hn hp _).2
    intro hb
    exact hn (hb.symm.trans hM)
  epsLog ψ M hM := by
    change satisfies M ψ.dneg at hM
    change satisfies M ψ
    unfold satisfies at hM ⊢
    simp only [Formula.dneg, Formula.neg, evalFormula] at hM
    apply (truth_eq _).2
    apply Classical.byContradiction
    intro hn'
    have hdn : ((evalFormula M Fin.elim0 ψ → False) → False) := (truth_eq _).1 hM
    exact hdn hn'

private theorem three_nontrivial : threeCHA.Nontrivial := by
  change Three.bot ≠ Three.top
  intro h
  cases h

private theorem three_nonboolean : ¬ threeCHA.IsBoolean := by
  intro h
  have he := h Three.mid
  change Three.mid = Three.top at he
  cases he

private theorem three_prime : threeCHA.BotCompletelyMeetPrime := by
  intro S hS
  apply Classical.byContradiction
  intro hn
  have hle : threeCHA.le Three.mid (threeCHA.sInf S) := by
    apply threeCHA.le_sInf
    intro x hx
    cases x with
    | bot => exact (hn hx).elim
    | mid => exact threeCHA.le_refl _
    | top => exact threeCHA.le_top _
  rw [hS] at hle
  exact hle

private def constantModel (H : CompleteHeytingAlg) (Sig : Signature) (x : H.carrier) :
    HModel H Sig where
  carrier := Unit
  funcInterp _ _ := ()
  relInterp _ _ := x

private theorem excluded_middle_gap (Sig : Signature) (r : Sig.Rel)
    (args : Fin (Sig.relArity r) → Term Sig 0) :
    entails twoCHA Sig Formula.top (Formula.or (Formula.rel r args) (Formula.rel r args).neg) ∧
    ¬ entails threeCHA Sig Formula.top (Formula.or (Formula.rel r args) (Formula.rel r args).neg) := by
  constructor
  · intro M _
    unfold satisfies
    simp only [Formula.neg, evalFormula]
    exact (truth_eq _).2 (Classical.em _)
  · intro h
    have ht : satisfies (constantModel threeCHA Sig Three.mid) Formula.top := by
      simp only [satisfies, evalFormula]
    have he := h _ ht
    simp only [satisfies, Formula.neg, evalFormula] at he <;>
      change Three.mid = Three.top at he <;> cases he

private theorem four_obstruction (f : CHAHom fourCHA twoCHA) :
    ¬ ∀ (x : fourCHA.carrier) (p : twoCHA.carrier),
      (f.toFun x → p) ↔ fourCHA.le x (canonEmbed fourCHA p) := by
  intro adj
  let a : fourCHA.carrier := (true, false)
  let b : fourCHA.carrier := (false, true)
  have ha : f.toFun a := by
    apply Classical.byContradiction
    intro hn
    have hle := (adj a False).1 hn
    rw [embed_false] at hle
    change (true = true → false = true) ∧ (false = true → false = true) at hle
    have hf := hle.1 rfl
    cases hf
  have hb : f.toFun b := by
    apply Classical.byContradiction
    intro hn
    have hle := (adj b False).1 hn
    rw [embed_false] at hle
    change (false = true → false = true) ∧ (true = true → false = true) at hle
    have hf := hle.2 rfl
    cases hf
  have hm : f.toFun (fourCHA.inf a b) := by
    rw [f.map_inf]
    exact And.intro ha hb
  have hbot : f.toFun fourCHA.bot := hm
  rw [f.map_bot] at hbot
  exact hbot

private theorem mid_to_top (Sig : Signature) {φ : Sentence Sig}
    (h : satisfies (constantModel threeCHA Sig Three.mid) φ) :
    satisfies (constantModel threeCHA Sig Three.top) φ := by
  let f := supportHom threeCHA three_nontrivial three_prime
  let i := embedHom threeCHA
  have hm := relabel_satisfies i (relabel_satisfies f h)
  have hx : (Three.mid : threeCHA.carrier) ≠ threeCHA.bot := by
    intro he
    change Three.mid = Three.bot at he
    cases he
  have he := (embed_eq_top threeCHA three_nontrivial _).2 hx
  change satisfies
    (constantModel threeCHA Sig (canonEmbed threeCHA (Three.mid ≠ threeCHA.bot))) φ at hm
  rw [he] at hm
  exact hm

private theorem top_constant_neg (Sig : Signature) (r : Sig.Rel)
    (args : Fin (Sig.relArity r) → Term Sig 0) (x : Three) :
    satisfies ((topModelFunctor Sig).obj (constantModel threeCHA Sig x))
      (Formula.rel r args).neg ↔ x ≠ Three.top := by
  unfold satisfies
  simp only [Formula.neg, evalFormula]
  exact truth_eq _

private theorem top_model_obstruction (Sig : Signature) (r : Sig.Rel)
    (args : Fin (Sig.relArity r) → Term Sig 0) :
    ¬ ∃ R : LogSysMorphism twoCHA threeCHA Sig, R.modF = topModelFunctor Sig := by
  intro h
  rcases h with ⟨R, hR⟩
  let ψ : Sentence Sig := (Formula.rel r args).neg
  have hcompat (M : HModel threeCHA Sig) :
      satisfies M (R.logF ψ) ↔ satisfies ((topModelFunctor Sig).obj M) ψ := by
    have hc := R.sat_compat M ψ
    rw [hR] at hc
    exact hc
  have hn : Three.mid ≠ Three.top := by
    intro he
    cases he
  have hm := (hcompat _).2 ((top_constant_neg Sig r args Three.mid).2 hn)
  have ht := (hcompat _).1 (mid_to_top Sig hm)
  exact (top_constant_neg Sig r args Three.top).1 ht rfl

theorem main_proof :
    (∀ (H : CompleteHeytingAlg) (Sig : Signature),
      H.Nontrivial →
      ∃ L : LogSysMorphism H twoCHA Sig, L.logF = id) ∧
    (∀ (H : CompleteHeytingAlg) (Sig : Signature),
      H.Nontrivial → H.BotCompletelyMeetPrime →
      ∃ (L : LogSysMorphism H twoCHA Sig) (R : LogSysMorphism twoCHA H Sig),
        L.logF = id ∧ R.logF = Formula.dneg ∧ Nonempty (LogSysAdjunction L R)) ∧
    (threeCHA.Nontrivial ∧ ¬ threeCHA.IsBoolean ∧ threeCHA.BotCompletelyMeetPrime ∧
      ∀ (Sig : Signature) (r : Sig.Rel) (hr : Sig.relArity r = 0),
        let atom : Sentence Sig := Formula.rel r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
        entails twoCHA Sig Formula.top (Formula.or atom atom.neg) ∧
        ¬ entails threeCHA Sig Formula.top (Formula.or atom atom.neg)) ∧
    ((∀ f : CHAHom fourCHA twoCHA,
        ¬ ∀ (x : fourCHA.carrier) (p : twoCHA.carrier),
          (f.toFun x → p) ↔ fourCHA.le x (canonEmbed fourCHA p)) ∧
     (∀ (Sig : Signature) (r : Sig.Rel), Sig.relArity r = 0 →
        ¬ ∃ R : LogSysMorphism twoCHA threeCHA Sig, R.modF = topModelFunctor Sig)) := by
  refine ⟨?_, ?_, ⟨three_nontrivial, three_nonboolean, three_prime, ?_⟩,
    ⟨four_obstruction, ?_⟩⟩
  · intro H Sig hn
    exact ⟨leftMorphism H Sig hn, rfl⟩
  · intro H Sig hn hp
    exact ⟨leftMorphism H Sig hn, rightMorphism H Sig hn hp, rfl, rfl,
      ⟨exactAdjunction H Sig hn hp⟩⟩
  · intro Sig r hr
    exact excluded_middle_gap Sig r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
  · intro Sig r hr
    exact top_model_obstruction Sig r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)

end HeytingLogicProof

theorem OMA.solution : type_of% @OMA.S_mo_58682.main := HeytingLogicProof.main_proof
