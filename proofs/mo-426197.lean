import OMAStatements.S_mo_426197
import Mathlib

namespace Sol

open OMA.S_mo_426197

/-! The abelian group structures as Mathlib groups -/

instance zeroI (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩

instance addI (A : AbGroup) : Add A.Carrier := ⟨A.add⟩

instance negI (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.Carrier :=
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.neg_add_cancel with add_comm := A.add_comm }

theorem add_def (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl

theorem zero_def (A : AbGroup) : A.zero = 0 := rfl

theorem neg_def (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl

theorem sub_def (A : AbGroup) (x y : A.Carrier) : A.sub x y = x - y := rfl

theorem sumList_eq (A : AbGroup) (l : List A.Carrier) : A.sumList l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [AbGroup.sumList, ih, List.sum_cons]
    rfl

/-! Generic lemmas on additive maps and list sums -/

theorem hom_add' {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : M) : f (x + y) = f x + f y := hf x y

theorem hom_sub' {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : M) : f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f hf) x y

theorem hom_zero' {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f hf)

theorem hom_sum {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) {n : ℕ} (z : Fin n → ℤ) (X : Fin n → M) :
    f (∑ r, z r • X r) = ∑ r, z r • f (X r) := by
  have h := map_sum (AddMonoidHom.mk' f hf) (fun r => z r • X r) Finset.univ
  simp only [map_zsmul, AddMonoidHom.mk'_apply] at h
  exact h

theorem list_sum_fin {ι M : Type*} [AddCommGroup M] {n : ℕ} (l : List ι) (g : ι → Fin n → M) :
    (l.map (fun a => ∑ r, g a r)).sum = ∑ r, (l.map (fun a => g a r)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_sub {ι M : Type*} [AddCommGroup M] (l : List ι) (f g : ι → M) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

theorem list_sum_add {ι M : Type*} [AddCommGroup M] (l : List ι) (f g : ι → M) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

theorem list_sum_zsmul {ι M : Type*} [AddCommGroup M] (l : List ι) (z : ℤ) (f : ι → M) :
    (l.map (fun a => z • f a)).sum = z • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]

theorem list_sum_hom {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → N)
    (hf : ∀ x y, f (x + y) = f x + f y) (l : List ι) (g : ι → M) :
    (l.map (fun a => f (g a))).sum = f ((l.map g).sum) := by
  induction l with
  | nil => simp [hom_zero' f hf]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, hf]

/-! Weights of a partition of unity -/

theorem w_sub {I : Type} {A : AbGroup} (P : PartOfUnity I A) (α : I) (x y : A.Carrier) :
    P.weight α (x - y) = P.weight α x - P.weight α y :=
  hom_sub' (P.weight α) (P.weight_add α) x y

theorem w_sum {I : Type} {A : AbGroup} (P : PartOfUnity I A) (α : I) {n : ℕ} (z : Fin n → ℤ)
    (X : Fin n → A.Carrier) : P.weight α (∑ r, z r • X r) = ∑ r, z r • P.weight α (X r) :=
  hom_sum (P.weight α) (P.weight_add α) z X

theorem w_zero {I : Type} {A : AbGroup} (P : PartOfUnity I A) (α : I) :
    P.weight α 0 = 0 := P.weight_zero α

theorem w_total {I : Type} {A : AbGroup} (P : PartOfUnity I A) (x : A.Carrier) :
    (P.cover.map (fun α => P.weight α x)).sum = x := by
  rw [← sumList_eq]
  exact P.sum_weight x

/-! Faces -/

theorem face_zero {p : ℕ} (j : Fin (p + 1)) : face (0 : Fin (p + 2)) j = j.succ := by
  apply Fin.ext
  unfold face
  have h : ¬ (j.val < (0 : Fin (p + 2)).val) := by simp
  rw [if_neg h]
  rfl

theorem face_succ_zero {p : ℕ} (r : Fin (p + 2)) : face r.succ (0 : Fin (p + 2)) = 0 := by
  apply Fin.ext
  unfold face
  have h : (0 : Fin (p + 2)).val < r.succ.val := by simp
  rw [if_pos h]
  rfl

theorem face_succ_succ {p : ℕ} (r : Fin (p + 2)) (j : Fin (p + 1)) :
    face r.succ j.succ = (face r j).succ := by
  apply Fin.ext
  unfold face
  by_cases h : j.val < r.val
  · have h' : j.succ.val < r.succ.val := by simp only [Fin.val_succ]; omega
    rw [if_pos h', if_pos h]
    rfl
  · have h' : ¬ j.succ.val < r.succ.val := by simp only [Fin.val_succ]; omega
    rw [if_neg h', if_neg h]
    rfl

theorem cons_face_zero {I : Type} {q : ℕ} (α : I) (σ : Fin (q + 1 + 1) → I) :
    (fun j => (Fin.cons α σ : Fin (q + 1 + 1 + 1) → I) (face 0 j)) = σ := by
  funext j
  rw [face_zero, Fin.cons_succ]

theorem cons_face_succ {I : Type} {q : ℕ} (α : I) (σ : Fin (q + 1 + 1) → I) (r : Fin (q + 1 + 1)) :
    (fun j => (Fin.cons α σ : Fin (q + 1 + 1 + 1) → I) (face r.succ j))
      = (Fin.cons α (fun j => σ (face r j)) : Fin (q + 1 + 1) → I) := by
  funext j
  induction j using Fin.cases with
  | zero => rw [face_succ_zero, Fin.cons_zero, Fin.cons_zero]
  | succ j => rw [face_succ_succ, Fin.cons_succ, Fin.cons_succ]

/-! The Cech coboundary as a signed sum -/

theorem altSum_eq (A : AbGroup) (m : ℕ) (f : Fin m → A.Carrier) :
    altSum A f = ∑ r : Fin m, ((-1 : ℤ) ^ (r : ℕ)) • f r := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_zero]
    rfl
  | succ m ih =>
    rw [altSum, ih (fun i => f i.succ), Fin.sum_univ_succ]
    simp only [add_def, neg_def, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, Finset.sum_neg_distrib, Fin.zero_eta]

theorem delta_eq {I : Type} (A : AbGroup) (p : ℕ) (c : CechCochain I A p)
    (σ : Fin (p + 2) → I) :
    cechDelta A p c σ = ∑ r : Fin (p + 2), ((-1 : ℤ) ^ (r : ℕ)) • c (fun j => σ (face r j)) := by
  unfold cechDelta
  rw [altSum_eq]

theorem delta_eq' {I : Type} (A : AbGroup) (p : ℕ) (c : (Fin (p + 1) → I) → A.Carrier)
    (σ : Fin (p + 2) → I) :
    cechDelta A p c σ = ∑ r : Fin (p + 2), ((-1 : ℤ) ^ (r : ℕ)) • c (fun j => σ (face r j)) :=
  delta_eq A p c σ

theorem delta_add {I : Type} (A : AbGroup) (p : ℕ) (c₁ c₂ : CechCochain I A p)
    (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => c₁ τ + c₂ τ) σ = cechDelta A p c₁ σ + cechDelta A p c₂ σ := by
  simp only [delta_eq', delta_eq, smul_add, Finset.sum_add_distrib]

theorem delta_sub {I : Type} (A : AbGroup) (p : ℕ) (c₁ c₂ : CechCochain I A p)
    (σ : Fin (p + 2) → I) :
    cechDelta A p (fun τ => c₁ τ - c₂ τ) σ = cechDelta A p c₁ σ - cechDelta A p c₂ σ := by
  simp only [delta_eq', delta_eq, smul_sub, Finset.sum_sub_distrib]

theorem delta_d {I : Type} (ctx : CechDeRhamCtx I) (k p : ℕ) (c : CechCochain I (ctx.forms k) p)
    (σ : Fin (p + 2) → I) :
    dCochain ctx k (p + 1) (cechDelta (ctx.forms k) p c) σ
      = cechDelta (ctx.forms (k + 1)) p (dCochain ctx k p c) σ := by
  simp only [dCochain, delta_eq]
  exact hom_sum (ctx.d k) (ctx.d_add k) _ _

/-! The contracting homotopy of a partition of unity -/

/-- `(K c)(τ) = Σ_α w_α (c (α, τ))`. -/
def Kh {I : Type} {A : AbGroup} (P : PartOfUnity I A) {q : ℕ} (c : CechCochain I A (q + 1)) :
    CechCochain I A q :=
  fun τ => (P.cover.map (fun α => P.weight α (c (Fin.cons α τ)))).sum

theorem Kh_zero {I : Type} {A : AbGroup} (P : PartOfUnity I A) {q : ℕ}
    (c : CechCochain I A (q + 1)) (hc : ∀ τ, c τ = 0) (σ : Fin (q + 1) → I) : Kh P c σ = 0 := by
  simp only [Kh, hc, w_zero]
  simp

theorem homotopy {I : Type} {A : AbGroup} (P : PartOfUnity I A) {q : ℕ}
    (c : CechCochain I A (q + 1)) (σ : Fin (q + 2) → I) :
    cechDelta A q (Kh P c) σ = c σ - Kh P (cechDelta A (q + 1) c) σ := by
  have h1 : ∀ α : I, cechDelta A (q + 1) c (Fin.cons α σ)
      = c σ - ∑ r : Fin (q + 2), ((-1 : ℤ) ^ (r : ℕ)) • c (Fin.cons α (fun j => σ (face r j))) := by
    intro α
    rw [delta_eq, Fin.sum_univ_succ, cons_face_zero]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, cons_face_succ, sub_eq_add_neg]
  have hK : Kh P (cechDelta A (q + 1) c) σ
      = c σ - ∑ r : Fin (q + 2), ((-1 : ℤ) ^ (r : ℕ)) •
          (P.cover.map (fun α => P.weight α (c (Fin.cons α (fun j => σ (face r j)))))).sum := by
    simp only [Kh, h1, w_sub, w_sum, list_sum_sub, list_sum_fin, list_sum_zsmul, w_total]
  rw [hK, delta_eq]
  simp only [Kh, sub_sub_cancel]

/-! Part 1: connections on principal 1-bundles -/

/-- The partition-of-unity connection. -/
def conn1Of {I : Type} (ctx : Principal1BundleCtx I) : Principal1Conn ctx where
  A k := (ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α k))).sum
  gauge_law j k := by
    have hw : ∀ α x y, ctx.pou.weight α (x + y) = ctx.pou.weight α x + ctx.pou.weight α y :=
      ctx.pou.weight_add
    have had : ∀ g x y, ctx.ad g (x + y) = ctx.ad g x + ctx.ad g y := ctx.ad_add
    have e1 : ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α k))
        = ctx.pou.cover.map (fun α => ctx.ad (ctx.G.inv (ctx.gCocycle j k))
            (ctx.pou.weight α (ctx.mcForm α j)) + ctx.pou.weight α (ctx.mcForm j k)) := by
      apply List.map_congr_left
      intro α _
      rw [ctx.mc_cocycle α j k, add_def, hw, ← ctx.ad_weight]
    show (ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α k))).sum
      = ctx.gAlg.add (ctx.ad (ctx.G.inv (ctx.gCocycle j k))
          (ctx.pou.cover.map (fun α => ctx.pou.weight α (ctx.mcForm α j))).sum) (ctx.mcForm j k)
    rw [e1, list_sum_add, w_total, list_sum_hom (ctx.ad _) (had _), add_def]

/-! Part 2: Deligne connections by iterating the homotopy -/

section Deligne

variable {I : Type} (ctx : CechDeRhamCtx I) (m : ℕ) (θ : CechCochain I (ctx.forms 1) (m + 1))

/-- `θ` extended by zero to tuples of every length. -/
def thetaExt (n : ℕ) (τ : Fin n → I) : (ctx.forms 1).Carrier :=
  if h : n = m + 1 + 1 then θ (fun i => τ (Fin.cast h.symm i)) else 0

/-- `G k = (K d)^k K θ`, evaluated on tuples of every length. -/
def G : (k : ℕ) → (n : ℕ) → (Fin n → I) → (ctx.forms (k + 1)).Carrier
  | 0, n, τ => ((ctx.pou 1).cover.map
      (fun α => (ctx.pou 1).weight α (thetaExt ctx m θ (n + 1) (Fin.cons α τ)))).sum
  | k + 1, n, τ => ((ctx.pou (k + 1 + 1)).cover.map
      (fun α => (ctx.pou (k + 1 + 1)).weight α (ctx.d (k + 1) (G k (n + 1) (Fin.cons α τ))))).sum

theorem thetaExt_eq (τ : Fin (m + 1 + 1) → I) : thetaExt ctx m θ (m + 1 + 1) τ = θ τ := by
  unfold thetaExt
  exact dif_pos rfl

theorem G_zero_eq : G ctx m θ 0 (m + 1) = Kh (ctx.pou 1) θ := by
  funext σ
  simp only [G, Kh, thetaExt_eq]

theorem top_eq (hδ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (σ : Fin (m + 1 + 1) → I) : cechDelta (ctx.forms 1) m (G ctx m θ 0 (m + 1)) σ = θ σ := by
  have h := homotopy (ctx.pou 1) θ σ
  rw [Kh_zero _ _ hδ, sub_zero] at h
  exact (congrArg (fun c : CechCochain I (ctx.forms 1) m => cechDelta (ctx.forms 1) m c σ)
    (G_zero_eq ctx m θ)).trans h

theorem step_eq (k q : ℕ)
    (hL : ∀ ρ : Fin (q + 1 + 1 + 1) → I,
      ctx.d (k + 1) (cechDelta (ctx.forms (k + 1)) (q + 1) (G ctx m θ k (q + 1 + 1)) ρ) = 0)
    (τ : Fin (q + 1 + 1) → I) :
    cechDelta (ctx.forms (k + 1 + 1)) q (G ctx m θ (k + 1) (q + 1)) τ
      = ctx.d (k + 1) (G ctx m θ k (q + 1 + 1) τ) := by
  have hz : ∀ ρ : Fin (q + 1 + 1 + 1) → I, cechDelta (ctx.forms (k + 1 + 1)) (q + 1)
      (fun τ : Fin (q + 1 + 1) → I => ctx.d (k + 1) (G ctx m θ k (q + 1 + 1) τ)) ρ = 0 := by
    intro ρ
    exact (delta_d ctx (k + 1) (q + 1) (G ctx m θ k (q + 1 + 1)) ρ).symm.trans (hL ρ)
  have h := homotopy (ctx.pou (k + 1 + 1))
    (fun τ : Fin (q + 1 + 1) → I => ctx.d (k + 1) (G ctx m θ k (q + 1 + 1) τ)) τ
  rw [Kh_zero _ _ hz, sub_zero] at h
  exact h

theorem L_aux (hδ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) :
    ∀ (k q : ℕ), q + k = m → ∀ τ : Fin (q + 2) → I,
      ctx.d (k + 1) (cechDelta (ctx.forms (k + 1)) q (G ctx m θ k (q + 1)) τ) = 0 := by
  intro k
  induction k with
  | zero =>
    intro q hq τ
    have hq' : q = m := by omega
    subst hq'
    exact (congrArg (ctx.d 1) (top_eq ctx _ θ hδ τ)).trans (hd τ)
  | succ k ih =>
    intro q hq τ
    exact (congrArg (ctx.d (k + 1 + 1)) (step_eq ctx m θ k q (ih (q + 1) (by omega)) τ)).trans
      (ctx.dd_zero (k + 1) _)

/-- The family of forms `ω_{p,k}`. -/
def omegaFam : ∀ (p k : ℕ), p + k = m + 1 → 1 ≤ k → CechCochain I (ctx.forms k) p
  | _, 0, _, hk => absurd hk (by decide)
  | p, k + 1, _, _ => G ctx m θ k (p + 1)

/-- The Deligne connection. -/
def delConn (hδ : ∀ σ, cechDelta (ctx.forms 1) (m + 1) θ σ = (ctx.forms 1).zero)
    (hd : ∀ σ, dCochain ctx 1 (m + 1) θ σ = (ctx.forms 2).zero) : DeligneNConn ctx m θ where
  omega := omegaFam ctx m θ
  top_law σ := top_eq ctx m θ hδ σ
  step_law p k h1 h2 hk σ := by
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k => exact step_eq ctx m θ k p (L_aux ctx m θ hδ hd k (p + 1) (by omega)) σ

end Deligne

theorem part2 : ∀ (I : Type) (ctx : CechDeRhamCtx I) (m : ℕ)
    (theta : CechCochain I (ctx.forms 1) (m + 1)),
    (∀ σ, cechDelta (ctx.forms 1) (m + 1) theta σ = (ctx.forms 1).zero) →
    (∀ σ, dCochain ctx 1 (m + 1) theta σ = (ctx.forms 2).zero) →
    ∃ conn : DeligneNConn ctx m theta,
      (∀ σ, cechDelta (ctx.forms (m + 2)) 0 (deligneCurvature conn) σ =
        (ctx.forms (m + 2)).zero) ∧
      (∀ σ, dCochain ctx (m + 2) 0 (deligneCurvature conn) σ =
        (ctx.forms (m + 3)).zero) := by
  intro I ctx m θ hδ hd
  refine ⟨delConn ctx m θ hδ hd, ?_, ?_⟩
  · intro σ
    have h1 := delta_d ctx (m + 1) 0 (G ctx m θ m 1) σ
    have h2 := L_aux ctx m θ hδ hd m 0 (by omega) σ
    exact h1.symm.trans h2
  · intro σ
    exact ctx.dd_zero (m + 1) _

/-! Part 3: String connections -/

section String

variable {I : Type} (ctx : StringBundleCtx I)

/-- The connective structure `a = K θ`. -/
def strConn : CechCochain I (ctx.cdr.forms 1) 1 :=
  Kh (ctx.cdr.pou 1) (ctx.gerbeTheta (conn1Of ctx.base))

/-- `d a - tr`. -/
def strF : CechCochain I (ctx.cdr.forms 2) 1 :=
  fun σ => dCochain ctx.cdr 1 1 (strConn ctx) σ - ctx.tr (conn1Of ctx.base) σ

/-- The curving `B = K (d a - tr)`. -/
def strCurv : CechCochain I (ctx.cdr.forms 2) 0 :=
  Kh (ctx.cdr.pou 2) (strF ctx)

theorem strConn_law (σ : Fin 3 → I) :
    cechDelta (ctx.cdr.forms 1) 1 (strConn ctx) σ = ctx.gerbeTheta (conn1Of ctx.base) σ := by
  unfold strConn
  rw [homotopy, Kh_zero _ _ (fun τ => ctx.delta_theta _ τ), sub_zero]

theorem strF_delta (τ : Fin 3 → I) : cechDelta (ctx.cdr.forms 2) 1 (strF ctx) τ = 0 := by
  have h1 : cechDelta (ctx.cdr.forms 2) 1 (strF ctx) τ
      = cechDelta (ctx.cdr.forms 2) 1 (dCochain ctx.cdr 1 1 (strConn ctx)) τ
        - cechDelta (ctx.cdr.forms 2) 1 (ctx.tr (conn1Of ctx.base)) τ :=
    delta_sub (ctx.cdr.forms 2) 1 (dCochain ctx.cdr 1 1 (strConn ctx))
      (ctx.tr (conn1Of ctx.base)) τ
  have h2 : cechDelta (ctx.cdr.forms 2) 1 (dCochain ctx.cdr 1 1 (strConn ctx)) τ
      = ctx.cdr.d 1 (ctx.gerbeTheta (conn1Of ctx.base) τ) := by
    rw [← strConn_law ctx τ]
    exact (delta_d ctx.cdr 1 1 (strConn ctx) τ).symm
  rw [h1, h2, sub_eq_zero]
  exact ctx.d_theta _ τ

theorem strCurv_law (σ : Fin 2 → I) :
    cechDelta (ctx.cdr.forms 2) 0 (strCurv ctx) σ
      = (ctx.cdr.forms 2).sub (dCochain ctx.cdr 1 1 (strConn ctx) σ)
          (ctx.tr (conn1Of ctx.base) σ) := by
  unfold strCurv
  rw [homotopy, Kh_zero _ _ (strF_delta ctx), sub_zero]
  rfl

/-- The String 2-connection. -/
def strS : String2Conn ctx where
  conn1 := conn1Of ctx.base
  connective := strConn ctx
  curving := strCurv ctx
  connective_law := strConn_law ctx
  curving_law := strCurv_law ctx

end String

theorem part3 (I : Type) (ctx : StringBundleCtx I) :
    ∃ S : String2Conn ctx,
      (∀ σ, cechDelta (ctx.cdr.forms 3) 0 (stringCurvature S) σ = (ctx.cdr.forms 3).zero) ∧
      (∀ σ, dCochain ctx.cdr 3 0 (stringCurvature S) σ = ctx.pontryagin S.conn1 σ) := by
  refine ⟨strS ctx, ?_, ?_⟩
  · intro τ
    show cechDelta (ctx.cdr.forms 3) 0 (stringCurvature (strS ctx)) τ = 0
    have h1 : cechDelta (ctx.cdr.forms 3) 0 (stringCurvature (strS ctx)) τ
        = cechDelta (ctx.cdr.forms 3) 0 (dCochain ctx.cdr 2 0 (strCurv ctx)) τ
          + cechDelta (ctx.cdr.forms 3) 0 (ctx.cs (conn1Of ctx.base)) τ :=
      delta_add (ctx.cdr.forms 3) 0 (dCochain ctx.cdr 2 0 (strCurv ctx))
        (ctx.cs (conn1Of ctx.base)) τ
    have h2 : cechDelta (ctx.cdr.forms 3) 0 (dCochain ctx.cdr 2 0 (strCurv ctx)) τ
        = ctx.cdr.d 2 (cechDelta (ctx.cdr.forms 2) 0 (strCurv ctx) τ) :=
      (delta_d ctx.cdr 2 0 (strCurv ctx) τ).symm
    have h3 : ctx.cdr.d 2 (dCochain ctx.cdr 1 1 (strConn ctx) τ) = 0 := ctx.cdr.dd_zero 1 _
    have h4 : ctx.cdr.d 2 (ctx.tr (conn1Of ctx.base) τ)
        = cechDelta (ctx.cdr.forms 3) 0 (ctx.cs (conn1Of ctx.base)) τ := ctx.d_tr _ τ
    rw [h1, h2, strCurv_law, sub_def, hom_sub' (ctx.cdr.d 2) (ctx.cdr.d_add 2), h3, h4,
      zero_sub, neg_add_cancel]
  · intro σ
    show ctx.cdr.d 3 (dCochain ctx.cdr 2 0 (strCurv ctx) σ + ctx.cs (conn1Of ctx.base) σ) = _
    have h3 : ctx.cdr.d 3 (dCochain ctx.cdr 2 0 (strCurv ctx) σ) = 0 := ctx.cdr.dd_zero 2 _
    rw [hom_add' (ctx.cdr.d 3) (ctx.cdr.d_add 3), h3, zero_add]
    exact ctx.d_cs _ σ

/-! Part 4: the fake-flatness obstruction -/

theorem part4a (ctx : TwoPatch2Bundle) (ht : ∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero)
    (hθ : ctx.int1 ctx.theta1 ≠ 0) : ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  rintro ⟨C⟩
  have hd : ∀ i, ctx.d1 i (C.A i) = (ctx.form2Patch i).zero := by
    intro i
    have h := C.fake_flat i
    rw [ht, (ctx.form2Patch i).add_zero] at h
    exact h
  have h0 := ctx.stokes_false (C.A false)
  have h1 := ctx.stokes_true (C.A true)
  rw [hd, ctx.int2_zero] at h0 h1
  have hg := congrArg ctx.int1 C.gauge_law
  rw [ctx.int1_sub] at hg
  apply hθ
  rw [← hg]
  omega

/-- The integers as a group of forms. -/
def intAb : AbGroup where
  Carrier := ℤ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => Int.add_assoc a b c
  zero_add := fun a => Int.zero_add a
  add_zero := fun a => Int.add_zero a
  add_comm := fun a b => Int.add_comm a b
  neg_add_cancel := fun a => Int.add_left_neg a

/-- Negation of integers. -/
def negZ (x : ℤ) : ℤ := -x

/-- A two-patch model with first Chern period one. -/
def exCtx : TwoPatch2Bundle where
  form1Patch := fun _ => intAb
  form1Overlap := intAb
  form2Patch := fun _ => intAb
  form2Gerbe := fun _ => intAb
  res1 := fun _ x => x
  d1 := fun _ x => x
  tMap := fun _ _ => (0 : ℤ)
  theta1 := (1 : ℤ)
  int2 := fun i x => if i then negZ x else x
  int1 := fun x => x
  int2_zero := by intro i; cases i <;> rfl
  int1_sub := fun _ _ => Int.sub_eq_add_neg.symm
  stokes_false := fun _ => rfl
  stokes_true := fun _ => rfl

/-- A general 2-connection on the model. -/
def exGen : TwoPatchGeneral2Conn exCtx where
  A := fun i => if i then (1 : ℤ) else (0 : ℤ)
  B := fun _ => (0 : ℤ)
  gauge_law := rfl

theorem part4b : ∃ ctx : TwoPatch2Bundle,
    (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) ∧
    ctx.int1 ctx.theta1 ≠ 0 ∧
    Nonempty (TwoPatchGeneral2Conn ctx) ∧
    ¬ Nonempty (TwoPatchFakeFlat2Conn ctx) := by
  have ht : ∀ i b, exCtx.tMap i b = (exCtx.form2Patch i).zero := fun _ _ => rfl
  have hθ : exCtx.int1 exCtx.theta1 ≠ 0 := by
    show (1 : ℤ) ≠ 0
    decide
  exact ⟨exCtx, ht, hθ, ⟨exGen⟩, part4a exCtx ht hθ⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_426197.main :=
  ⟨fun _ ctx => ⟨Sol.conn1Of ctx⟩, Sol.part2, Sol.part3,
    ⟨fun ctx ht hθ => Sol.part4a ctx ht hθ, Sol.part4b⟩⟩
