import OMAStatements.S_mo_353748

namespace Sol

theorem bool_cube {x : Bool} (h : (x && x && x) = false) : x = false := by
  cases x
  · rfl
  · exact absurd h (by decide)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, ?_⟩
      exact Prod.ext (by show 2 * ((x - y) / 2) + y = x; omega) rfl
    · rintro ⟨a, b, h⟩
      have h1 : 2 * a + b = x := congrArg Prod.fst h
      have h2 : b = y := congrArg Prod.snd h
      omega
  · intro x y
    refine ⟨y + 2 * x, -x, ?_, ?_⟩
    · exact Prod.ext (by show -(-x) = x; omega) (by show y + 2 * x + 2 * (-x) = y; omega)
    · intro i j h
      have h1 : -j = x := congrArg Prod.fst h
      have h2 : i + 2 * j = y := congrArg Prod.snd h
      exact Prod.ext (by show i = y + 2 * x; omega) (by show j = -x; omega)
  · intro A B U V ra rb sa sb ca cb hca hcb hsa hsb h
    obtain ⟨a, b, hab⟩ := h true
    have h1 : ra a = false := Sol.bool_cube ((hca a).symm.trans (hsa (ca a)))
    have h2 : rb b = false := Sol.bool_cube ((hcb b).symm.trans (hsb (cb b)))
    rw [h1, h2] at hab
    exact absurd hab (by decide)
