import OMAStatements.S_mo_454616
import Mathlib

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare
    h1 h2 h3 h4 h5 h6 h7 h8
  haveI : Nonempty V := ⟨lattice 0⟩
  obtain ⟨v0, hv0⟩ := h1 (fun n j => Classical.epsilon (fun v => mul n v = lattice j))
  have hlat : ∀ n j, mul n v0 ≠ lattice j := by
    intro n j hj
    have hspec : mul n (Classical.epsilon (fun v => mul n v = lattice j)) = lattice j :=
      @Classical.epsilon_spec V (fun v => mul n v = lattice j) ⟨v0, hj⟩
    exact hv0 n j (h3 n _ _ (hj.trans hspec.symm))
  obtain ⟨k, hk⟩ := h2 v0
  have hpow : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n hn
    rw [h7, h6, hk, h4] at hn
    obtain ⟨j, hj⟩ := h5 _ hn
    exact hlat n j hj
  refine ⟨cexp k, hpow, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := h8 a
  rw [ha] at hn
  exact hpow n hn
