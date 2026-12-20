import OMAStatements.S_mo_271688
import Mathlib

namespace Sol
open OMA.S_mo_271688

theorem zmod3_fact : ∀ X Y Z : ZMod 3,
    2*X*X - 4*Y*Y + Y*Z + Z*Y - 4*Z*Z = 0 → 4*X - 3*Y - 3*Z ≠ 1 := by
  decide

theorem no_sol_mod3 (x y z : Int) (h : 2*x*x - 4*y*y + y*z + z*y - 4*z*z = 0)
    (hc : 4*x - 3*y - 3*z = 1) : False := by
  have h1 := congrArg (Int.cast : Int → ZMod 3) h
  have h2 := congrArg (Int.cast : Int → ZMod 3) hc
  push_cast at h1 h2
  exact zmod3_fact _ _ _ h1 h2

theorem block_pair (u v : L3Vec) : (block 2 1 2).pair u v =
    2 * u.x * v.x - 4 * u.y * v.y + u.y * v.z + u.z * v.y - 4 * u.z * v.z := by
  simp only [block]
  ring

theorem pair_v1 (e : L3Vec) : (block 2 1 2).pair polV1 e = 2 * e.x := by
  rw [block_pair]
  simp only [polV1]
  ring

theorem pair_v2 (e : L3Vec) : (block 2 1 2).pair polV2 e = 4 * e.x - 3 * e.y - 3 * e.z := by
  rw [block_pair]
  simp only [polV2]
  ring

end Sol

open OMA.S_mo_271688 in
theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta H1 H2 H3
  obtain ⟨m, A, hm⟩ := H1 (block 2 1 2) 2 1 2 (by norm_num) (by norm_num) (fun _ _ => rfl)
    l3Embed l3Retract
    (fun u v => by
      simp only [l3Embed, addL, addU]
      congr 1 <;> ring)
    (fun _ _ => rfl)
    (fun _ => rfl)
    (fun u v => by
      rw [Sol.block_pair]
      simp only [u3Lattice, l3Embed]
      ring)
  have hirr1 : ∀ e : L3Vec, (block 2 1 2).pair e e = 0 → (block 2 1 2).pair polV1 e ≠ 1 := by
    intro e _
    rw [Sol.pair_v1]
    omega
  have hirr2 : ∀ e : L3Vec, (block 2 1 2).pair e e = 0 → (block 2 1 2).pair polV2 e ≠ 1 := by
    intro e he hc
    rw [Sol.block_pair] at he
    rw [Sol.pair_v2] at hc
    exact Sol.no_sol_mod3 e.x e.y e.z he hc
  have p1 : 0 < (block 2 1 2).pair polV1 polV1 := by
    rw [Sol.pair_v1]
    simp only [polV1]
    norm_num
  have p1' : (block 2 1 2).pair polV1 polV1 = 2 := by
    rw [Sol.pair_v1]
    simp only [polV1]
    norm_num
  have p2 : 0 < (block 2 1 2).pair polV1 polV2 := by
    rw [Sol.pair_v1]
    simp only [polV2]
    norm_num
  have p2' : (block 2 1 2).pair polV2 polV2 = 2 := by
    rw [Sol.pair_v2]
    simp only [polV2]
    norm_num
  obtain ⟨C, hC, hθC⟩ := H2 m A (block 2 1 2) hm polV1 p1 p1' hirr1
  obtain ⟨D, hD, hθD⟩ := H2 m A (block 2 1 2) hm polV2 p2 p2' hirr2
  refine ⟨C, D, ?_, by rw [hC, hD], by rw [hC, hD]⟩
  intro hCD
  subst hCD
  obtain ⟨g, hg⟩ := H3 m A (block 2 1 2) hm C polV1 polV2 hθC hθD
  have h := g.map_pair polV1 (g.invFun ⟨1, 1, 0⟩)
  rw [hg, g.right_inv, Sol.pair_v2, Sol.pair_v1] at h
  simp only at h
  omega
