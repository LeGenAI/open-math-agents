import OMAStatements.S_mo_316305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H
    h1 h2 h3 hP hQ hdeg hH hfin
  apply h1
  intro y
  by_contra hinf
  have hinj : Function.Injective pull := by
    intro a b hab
    apply hP
    intro t
    rw [← hQ a t, ← hQ b t, hab]
  have hsurj : Function.Surjective pull :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨a, ha⟩ := hsurj H
  obtain ⟨D, hD, hDsub⟩ := h3 _ (h2 y) hinf
  have h0 : deg (pull a) D = 0 := hdeg a D hD y (fun x hx => hDsub hx)
  have hpos := hH D hD
  rw [← ha, h0] at hpos
  exact lt_irrefl _ hpos
