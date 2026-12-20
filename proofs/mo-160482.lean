import OMAStatements.S_mo_160482

namespace Sol

open OMA.S_mo_160482

/-- One syntactic context step, mirroring `act`. -/
def actF (a : F) : Frame → F
  | .n => F.neg a
  | .b => F.box a
  | .u x => F.univ x a
  | .left q => F.arr a q
  | .right p => F.arr p a

/-- A syntactic context, mirroring `run`. -/
def runF : List Frame → F → F
  | [], a => a
  | f :: fs, a => runF fs (actF a f)

/-- Two formulas are equivalent when every context proves both or neither. -/
def S (s4 : Bool) : Setoid F where
  r p q := ∀ c, Der s4 (runF c p) ↔ Der s4 (runF c q)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

theorem cong (s4 : Bool) (fr : Frame) {p q : F} (h : (S s4).r p q) :
    (S s4).r (actF p fr) (actF q fr) :=
  fun c => h (fr :: c)

/-- The Lindenbaum matrix. -/
def TM (s4 : Bool) : MatrixModel where
  A := Quotient (S s4)
  pred k l := Quotient.mk (S s4) (F.atom k l)
  N := Quotient.lift (fun p => Quotient.mk (S s4) (F.neg p))
    (fun _ _ h => Quotient.sound (cong s4 .n h))
  I := Quotient.lift₂ (fun p q => Quotient.mk (S s4) (F.arr p q))
    (fun _ q p' _ hp hq => Quotient.sound
      (fun c => (cong s4 (.left q) hp c).trans (cong s4 (.right p') hq c)))
  B := Quotient.lift (fun p => Quotient.mk (S s4) (F.box p))
    (fun _ _ h => Quotient.sound (cong s4 .b h))
  U x := Quotient.lift (fun p => Quotient.mk (S s4) (F.univ x p))
    (fun _ _ h => Quotient.sound (cong s4 (.u x) h))
  D := Quotient.lift (fun p => Der s4 p) (fun _ _ h => propext (h []))

theorem val_TM (s4 : Bool) (p : F) : val (TM s4) p = Quotient.mk (S s4) p := by
  induction p with
  | atom k l => rfl
  | neg p ih => exact (congrArg (TM s4).N ih).trans rfl
  | arr p q ihp ihq =>
    exact (congrArg (fun a => (TM s4).I a (val (TM s4) q)) ihp).trans
      ((congrArg (fun b => (TM s4).I (Quotient.mk (S s4) p) b) ihq).trans rfl)
  | box p ih => exact (congrArg (TM s4).B ih).trans rfl
  | univ x p ih => exact (congrArg ((TM s4).U x) ih).trans rfl

theorem run_TM (s4 : Bool) (c : List Frame) (p : F) :
    run (TM s4) c (Quotient.mk (S s4) p) = Quotient.mk (S s4) (runF c p) := by
  induction c generalizing p with
  | nil => rfl
  | cons fr c ih =>
    have h : act (TM s4) (Quotient.mk (S s4) p) fr = Quotient.mk (S s4) (actF p fr) := by
      cases fr with
      | n => rfl
      | b => rfl
      | u x => rfl
      | left q =>
        exact (congrArg ((TM s4).I (Quotient.mk (S s4) p)) (val_TM s4 q)).trans rfl
      | right q =>
        exact (congrArg (fun b => (TM s4).I b (Quotient.mk (S s4) p)) (val_TM s4 q)).trans rfl
    exact (congrArg (run (TM s4) c) h).trans (ih (actF p fr))

theorem adm_TM (s4 : Bool) : admissible s4 (TM s4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [val_TM]
    exact Der.ax hp
  · intro a b
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    obtain ⟨q, rfl⟩ := Quotient.exists_rep b
    show Der s4 (F.arr p q) → Der s4 p → Der s4 q
    exact fun h1 h2 => Der.mp h1 h2
  · intro a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    show Der s4 p → Der s4 (F.box p)
    exact fun h => Der.nec h
  · intro x a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    show Der s4 p → Der s4 (F.univ x p)
    exact fun h => Der.gen x h

theorem red_TM (s4 : Bool) : reduced (TM s4) := by
  intro a b h
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have hpq : (S s4).r p q := by
    intro c
    have hc := h c
    rw [run_TM, run_TM] at hc
    exact hc
  exact Quotient.sound hpq

theorem sound (s4 : Bool) (p : F) (h : Der s4 p) (M : MatrixModel) (hM : admissible s4 M) :
    M.D (val M p) := by
  induction h with
  | ax ha => exact hM.1 _ ha
  | @mp p q _ _ ih1 ih2 => exact hM.2.1 (val M p) (val M q) ih1 ih2
  | @nec p _ ih => exact hM.2.2.1 (val M p) ih
  | @gen x p _ ih => exact hM.2.2.2 x (val M p) ih

theorem complete (s4 : Bool) (p : F)
    (h : ∀ M : MatrixModel, admissible s4 M → reduced M → M.D (val M p)) : Der s4 p := by
  have h1 := h (TM s4) (adm_TM s4) (red_TM s4)
  rw [val_TM] at h1
  exact h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  exact ⟨fun h M hM _ => Sol.sound s4 p h M hM, fun h => Sol.complete s4 p h⟩
