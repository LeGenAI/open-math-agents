import OMAStatements.S_mo_361513
import Mathlib

namespace Sol
open OMA.S_mo_361513

noncomputable section
variable {X : Type} [TopologicalSpace X] (b : X)

theorem plug_emb {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (k : Fin m) :
    plug e t s (e k) = s k := by
  dsimp only [plug]
  split
  · next h => exact congrArg s (e.injective h.choose_spec)
  · next h => exact absurd ⟨k, rfl⟩ h

theorem plug_out {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n)
    (hj : ¬ ∃ k, e k = j) : plug e t s j = t j := by
  dsimp only [plug]
  split
  · next h => exact absurd h hj
  · rfl

theorem plug_self {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) : plug e t (t ∘ e) = t := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    exact plug_emb e t (t ∘ e) k
  · exact plug_out e t _ j h

theorem plug_refl {n : ℕ} (t s : Box n) :
    plug (Function.Embedding.refl (Fin n)) t s = s := by
  funext j
  exact plug_emb (Function.Embedding.refl (Fin n)) t s j

theorem plug_trans {l m n : ℕ} (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (t : Box n)
    (s : Box l) : plug a t (plug e (t ∘ a) s) = plug (e.trans a) t s := by
  funext j
  by_cases ha : ∃ k, a k = j
  · obtain ⟨k, rfl⟩ := ha
    rw [plug_emb a t (plug e (t ∘ a) s) k]
    by_cases he : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := he
      rw [plug_emb e (t ∘ a) s i]
      exact (plug_emb (e.trans a) t s i).symm
    · rw [plug_out e (t ∘ a) s k he]
      refine (plug_out (e.trans a) t s (a k) ?_).symm
      rintro ⟨i, hi⟩
      exact he ⟨i, a.injective hi⟩
  · rw [plug_out a t _ j ha]
    refine (plug_out (e.trans a) t s j ?_).symm
    rintro ⟨i, hi⟩
    exact ha ⟨e i, hi⟩

theorem edge_plug {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (h : edge s) :
    edge (plug e t s) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨e i, ?_⟩
  rw [plug_emb e t s i]
  exact hi

theorem plug_cont {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (fun p : Box n × Box m => plug e p.1 p.2) := by
  refine continuous_pi fun j => ?_
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    have hf : (fun p : Box n × Box m => plug e p.1 p.2 (e k)) = fun p => p.2 k := by
      funext p
      exact plug_emb e p.1 p.2 k
    rw [hf]
    exact (continuous_apply k).comp continuous_snd
  · have hf : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.1 j := by
      funext p
      exact plug_out e p.1 p.2 j h
    rw [hf]
    exact (continuous_apply j).comp continuous_fst

theorem plug_cont_right {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) :
    Continuous (fun s : Box m => plug e t s) :=
  (plug_cont e).comp (continuous_const.prodMk continuous_id)

def resL {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) : Loops b m :=
  ⟨x.2.val.comp ⟨fun s => plug e x.1 s, plug_cont_right e x.1⟩,
    fun s hs => x.2.property _ (edge_plug e x.1 s hs)⟩

def res {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) : Pair b m :=
  (x.1 ∘ e, resL b e x)

theorem resL_cont {m n : ℕ} (e : Fin m ↪ Fin n) : Continuous (resL b e) := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : Pair b n × Box m => p.1.2.val (plug e p.1.1 p.2)) :=
    Continuous.eval (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      ((plug_cont e).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact h

theorem res_cont {m n : ℕ} (e : Fin m ↪ Fin n) : Continuous (res b e) := by
  show Continuous fun x : Pair b n => ((x.1 ∘ e : Box m), resL b e x)
  refine Continuous.prodMk ?_ (resL_cont b e)
  exact continuous_pi fun k => (continuous_apply (e k)).comp continuous_fst

theorem wedge_res {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) (h : wedge b x) :
    wedge b (res b e x) := by
  rcases (h : edge x.1 ∨ ∀ t, x.2.val t = b) with h | h
  · obtain ⟨i, hi⟩ := h
    by_cases hr : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hr
      exact Or.inl ⟨k, hi⟩
    · refine Or.inr fun s => ?_
      show x.2.val (plug e x.1 s) = b
      refine x.2.property _ ⟨i, ?_⟩
      rw [plug_out e x.1 s i hr]
      exact hi
  · exact Or.inr fun s => h _

def dmap {m n : ℕ} (e : Fin m ↪ Fin n) : Level b n → Level b m :=
  Quot.lift (fun x => point b (res b e x))
    (fun x y h => Quot.sound ⟨wedge_res b e x h.1, wedge_res b e y h.2⟩)

theorem dmap_cont {m n : ℕ} (e : Fin m ↪ Fin n) : Continuous (dmap b e) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (res_cont b e))

def diag : Diagram b := fun _ _ e => ⟨dmap b e, dmap_cont b e⟩

theorem res_refl {n : ℕ} (x : Pair b n) : res b (Function.Embedding.refl (Fin n)) x = x := by
  refine Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun s => ?_))
  show x.2.val (plug (Function.Embedding.refl (Fin n)) x.1 s) = x.2.val s
  rw [plug_refl]

theorem res_trans {l m n : ℕ} (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (x : Pair b n) :
    res b e (res b a x) = res b (e.trans a) x := by
  refine Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun s => ?_))
  show x.2.val (plug a x.1 (plug e (x.1 ∘ a) s)) = x.2.val (plug (e.trans a) x.1 s)
  rw [plug_trans]

theorem wedge_val {n : ℕ} (x : Pair b n) (h : wedge b x) : x.2.val x.1 = b := by
  rcases (h : edge x.1 ∨ ∀ t, x.2.val t = b) with h | h
  · exact x.2.property _ h
  · exact h _

def ev (n : ℕ) : Level b n → X :=
  Quot.lift (fun x : Pair b n => x.2.val x.1)
    (fun x y h => (wedge_val b x h.1).trans (wedge_val b y h.2).symm)

theorem ev_cont (n : ℕ) : Continuous (ev b n) := by
  have h : Continuous (fun x : Pair b n => x.2.val x.1) :=
    Continuous.eval (continuous_subtype_val.comp continuous_snd) continuous_fst
  exact continuous_quot_lift _ h

theorem ev_dmap {m n : ℕ} (e : Fin m ↪ Fin n) (z : Level b n) :
    ev b m (dmap b e z) = ev b n z := by
  induction z using Quot.ind with
  | mk x =>
    show x.2.val (plug e x.1 (x.1 ∘ e)) = x.2.val x.1
    rw [plug_self]

def epsF : Quot (Glue b (diag b)) → X :=
  Quot.lift (fun P : Pieces b => ev b (P.1 + 1) P.2.2) (by
    intro P Q h
    cases h with
    | @face p q e he u v h1 h2 x => exact (ev_dmap b e x).symm)

theorem eps_cont : Continuous (epsF b) := by
  have h : Continuous (fun P : Pieces b => ev b (P.1 + 1) P.2.2) :=
    continuous_sigma fun p => (ev_cont b (p + 1)).comp continuous_snd
  exact continuous_quot_lift _ h

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y _ y
  refine ⟨Sol.diag y, ?_, ?_, ?_, ⟨Sol.epsF y, Sol.eps_cont y⟩, ?_⟩
  · intro m n e x
    exact ⟨Sol.resL y e x, fun s => rfl, rfl⟩
  · intro n x
    induction x using Quot.ind with
    | mk x => exact congrArg (OMA.S_mo_361513.point y) (Sol.res_refl y x)
  · intro l m n e a x
    induction x using Quot.ind with
    | mk x => exact congrArg (OMA.S_mo_361513.point y) (Sol.res_trans y e a x)
  · intro p u x
    rfl
