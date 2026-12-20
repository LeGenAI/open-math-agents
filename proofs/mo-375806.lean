import OMAStatements.S_mo_375806

namespace Sol

open OMA.S_mo_375806

theorem pext {A : Type} : ∀ (p q : Perm A), p.f = q.f → p = q
  | ⟨f1, i1, l1, r1⟩, ⟨f2, i2, l2, r2⟩, h => by
    have h' : f1 = f2 := h
    subst h'
    have hi : i1 = i2 := by
      funext a
      have h1 := l2 (i1 a)
      rw [r1] at h1
      exact h1.symm
    subst hi
    rfl

def pinv {A : Type} (g : Perm A) : Perm A := ⟨g.inv, g.f, g.right, g.left⟩

def lift {A : Type} (g : Perm A) : Perm (Perm A) where
  f p := compose g p
  inv p := compose (pinv g) p
  left p := pext _ _ (funext fun x => g.left (p.f x))
  right p := pext _ _ (funext fun x => g.right (p.f x))

theorem lift_ident {A : Type} : lift (ident : Perm A) = ident :=
  pext _ _ (funext fun _ => pext _ _ rfl)

theorem lift_compose {A : Type} (g h : Perm A) :
    lift (compose g h) = compose (lift g) (lift h) :=
  pext _ _ (funext fun _ => pext _ _ rfl)

def Ulift {C : Atlas} {A : Type} (F : Descent C A) : Descent C (Perm A) where
  step r := lift (F.step r)
  locally r := C.enlarge r _ _ (F.locally r) (fun _ hs => congrArg lift hs)
  unit u := (congrArg lift (F.unit u)).trans lift_ident
  cocycle r s h := (congrArg lift (F.cocycle r s h)).trans (lift_compose _ _)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  intro C n F
  refine ⟨Sol.pext, Sol.Ulift F, OMA.S_mo_375806.ident, fun p => p.f, fun p => p.inv,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro p i
    exact ⟨p.left i, p.right i⟩
  · intro r p i
    rfl
  · intro r p x
    exact congrArg p.inv ((F.step r).left x)
  · intro r p q
    constructor
    · intro h i
      subst h
      rfl
    · intro h
      exact Sol.pext _ _ (funext fun i => (h i).symm)
