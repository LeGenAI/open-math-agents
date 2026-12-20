import OMAStatements.S_mo_394454
import Mathlib

namespace Sol

theorem trait (I : Type) (a e : I → Int) (hT : OMA.S_mo_394454.TraitData I a e) :
    ∃ D : Int, ∀ i, a i = D * e i := by
  obtain ⟨m, h, edge, _, ⟨i0, hi0⟩, hconn, Scalar, z, Pic, H, K, zero, ell, pow, cl, res,
    zeroK, PicF, ofK, toF, hv, hpow, hres, hell, hK, tr, htr, ⟨hrt, hinj⟩, R, ord, val,
    hval, hu⟩ := hT
  obtain ⟨v, hedge, hz, hp⟩ := hv (h i0) hi0
  have hvi0 : v i0 ≠ z := fun hc => lt_irrefl _ ((hz i0).mp hc)
  have hall : ∀ j, v j = v i0 :=
    hconn i0 (fun j => v j = v i0) rfl (fun j k hjk hj => (hedge j k hjk).symm.trans hj)
  have hpm : pow m ell = zero := hp (fun i hc => hvi0 ((hall i).symm.trans hc))
  obtain ⟨x, hx⟩ := hpow hpm
  have h1 : ofK (res x) = toF zero := by rw [hres x, hx, hell]
  have h2 : res x = res tr := by rw [hK _ h1, hrt]
  have h3 : x = tr := hinj x tr h2
  have h4 : ell = zero := by rw [← hx, h3, htr]
  obtain ⟨u, hu'⟩ := hu h4
  exact ⟨ord u, fun i => (hu' i).trans (hval u i)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_394454.main := by
  intro B I coeff mult hT
  choose d hd using fun b => Sol.trait (I b) (coeff b) (mult b) (hT b)
  exact ⟨d, hd⟩
