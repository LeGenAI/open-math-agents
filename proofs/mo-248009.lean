import OMAStatements.S_mo_248009

namespace Sol

theorem glue_at_zero {T R S : Type} (plusR : R → R → R) (plusS : S → S → S)
    (zeroR : R) (zeroS : S) (a : T → R → S) (ξ : T → S → S) (η : T → R → R)
    (left right : T → R → S)
    (ha0 : ∀ t, a t zeroR = zeroS) (hR0 : ∀ x, plusR zeroR x = x)
    (hS0 : ∀ y, plusS zeroS y = y) (hcomm : ∀ x y, plusS x y = plusS y x)
    (hglue : ∀ t q, OMA.S_mo_248009.changeChart plusS (ξ t)
        (OMA.S_mo_248009.liftMap plusS (a t) (left t) q) =
      OMA.S_mo_248009.liftMap plusS (a t) (right t)
        (OMA.S_mo_248009.changeChart plusR (η t) q))
    (t : T) (x : R) :
    plusS (ξ t (a t x)) (left t x) = plusS (a t (η t x)) (right t x) := by
  have h1 := congrArg Prod.snd (hglue t (x, zeroR))
  have h2 : plusS (plusS (a t zeroR) (left t x)) (ξ t (a t x)) =
      plusS (a t (plusR zeroR (η t x))) (right t x) := h1
  rw [ha0, hS0, hR0] at h2
  exact (hcomm (ξ t (a t x)) (left t x)).trans h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η left right cl pull eps alb
    ha0 hR0 hS0 hcomm hglue hcl heps halb hinj
  apply hinj
  rw [heps, halb]
  apply hcl
  intro t x
  exact Sol.glue_at_zero plusR plusS zeroR zeroS a ξ η left right ha0 hR0 hS0 hcomm hglue t x
