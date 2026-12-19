import OMAStatements.S_mo_196016

namespace Sol
open OMA.S_mo_196016

section F2
variable {V : Type} (D : F2VecData V)

theorem f2_add_zero (x : V) : D.add x D.zero = x := by
  rw [D.add_comm x D.zero, D.zero_add x]

theorem f2_add_cancel_left (x y : V) : D.add x (D.add x y) = y := by
  rw [← D.add_assoc x x y, D.add_self x, D.zero_add y]

theorem f2_cancel_mid (p q r : V) : D.add (D.add p q) (D.add q r) = D.add p r := by
  rw [D.add_assoc p q (D.add q r), f2_add_cancel_left D q r]

end F2

theorem hga_cup1_zero_left {A : Type} (H : HomotopyGAlgF2 A) (b : A) :
    H.cup1 H.zero b = H.zero := by
  have h := H.cup1_add_left H.zero H.zero b
  rw [H.zero_add H.zero, H.add_self (H.cup1 H.zero b)] at h
  exact h

theorem hga_cup1_zero_right {A : Type} (H : HomotopyGAlgF2 A) (a : A) :
    H.cup1 a H.zero = H.zero := by
  have h := H.cup1_add_right a H.zero H.zero
  rw [H.zero_add H.zero, H.add_self (H.cup1 a H.zero)] at h
  exact h

theorem hga_d_cup1_of_cycles {A : Type} (H : HomotopyGAlgF2 A) (a b : A)
    (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    H.d (H.cup1 a b) = H.add (H.mul a b) (H.mul b a) := by
  have h := H.cup1_comm_htpy a b
  rw [ha, hb, hga_cup1_zero_left H b, hga_cup1_zero_right H a, H.zero_add H.zero,
    f2_add_zero H.toDGAlgF2.toF2VecData (H.d (H.cup1 a b))] at h
  exact h

theorem mod_act_zero_right {A M : Type} {alg : DGAlgF2 A} (mod : LeftDGModF2 alg M) (a : A) :
    mod.act a mod.zero = mod.zero := by
  have h := mod.act_add_right a mod.zero mod.zero
  rw [mod.zero_add mod.zero, mod.add_self (mod.act a mod.zero)] at h
  exact h

theorem mod_act_zero_left {A M : Type} {alg : DGAlgF2 A} (mod : LeftDGModF2 alg M) (m : M) :
    mod.act alg.zero m = mod.zero := by
  have h := mod.act_add_left alg.zero alg.zero m
  rw [alg.zero_add alg.zero, mod.add_self (mod.act alg.zero m)] at h
  exact h

theorem part1 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ m, rightAct mod m H.one = m) ∧
    (∀ m a b,
      mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
        (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
          (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
            (rightAssocHtpy (H := H) mod m a (H.d b)))) =
      mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b)) := by
  refine ⟨fun m => mod.act_one m, fun m a b => ?_⟩
  show mod.add (mod.dM (mod.act (H.cup1 a b) m))
      (mod.add (mod.act (H.cup1 a b) (mod.dM m))
        (mod.add (mod.act (H.cup1 (H.d a) b) m) (mod.act (H.cup1 a (H.d b)) m))) =
    mod.add (mod.act (H.mul a b) m) (mod.act b (mod.act a m))
  rw [mod.dM_act (H.cup1 a b) m,
    f2_cancel_mid mod.toF2VecData (mod.act (H.d (H.cup1 a b)) m)
      (mod.act (H.cup1 a b) (mod.dM m))
      (mod.add (mod.act (H.cup1 (H.d a) b) m) (mod.act (H.cup1 a (H.d b)) m)),
    ← mod.act_add_left (H.cup1 (H.d a) b) (H.cup1 a (H.d b)) m,
    ← mod.act_add_left (H.d (H.cup1 a b)) (H.add (H.cup1 (H.d a) b) (H.cup1 a (H.d b))) m,
    H.cup1_comm_htpy a b, mod.act_add_left (H.mul a b) (H.mul b a) m, mod.act_mul b a m]

theorem part2 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ a b, H.d a = H.zero → H.d b = H.zero →
      HomEq H.toF2VecData H.d (H.mul a b) (H.mul b a)) ∧
    (∀ m a b, mod.dM m = mod.zero → H.d a = H.zero → H.d b = H.zero →
      HomEq mod.toF2VecData mod.dM
        (rightAct mod (rightAct mod m a) b) (rightAct mod m (H.mul a b))) ∧
    (∀ m₁ m₂ a₁ a₂, mod.dM m₁ = mod.zero → H.d a₂ = H.zero →
      HomEq mod.toF2VecData mod.dM m₁ m₂ → HomEq H.toF2VecData H.d a₁ a₂ →
      HomEq mod.toF2VecData mod.dM (rightAct mod m₁ a₁) (rightAct mod m₂ a₂)) := by
  refine ⟨fun a b ha hb => ⟨H.cup1 a b, (hga_d_cup1_of_cycles H a b ha hb).symm⟩, ?_, ?_⟩
  · intro m a b hm ha hb
    refine ⟨mod.act (H.cup1 a b) m, ?_⟩
    show mod.add (mod.act b (mod.act a m)) (mod.act (H.mul a b) m) =
      mod.dM (mod.act (H.cup1 a b) m)
    rw [mod.dM_act (H.cup1 a b) m, hm, mod_act_zero_right mod (H.cup1 a b),
      f2_add_zero mod.toF2VecData (mod.act (H.d (H.cup1 a b)) m),
      hga_d_cup1_of_cycles H a b ha hb, mod.act_add_left (H.mul a b) (H.mul b a) m,
      mod.act_mul b a m, mod.add_comm (mod.act b (mod.act a m)) (mod.act (H.mul a b) m)]
  · intro m₁ m₂ a₁ a₂ hm₁ ha₂ hmm haa
    obtain ⟨u, hu⟩ := hmm
    obtain ⟨v, hv⟩ := haa
    have hu' : mod.add m₁ m₂ = mod.dM u := hu
    have hv' : H.add a₁ a₂ = H.d v := hv
    refine ⟨mod.add (mod.act v m₁) (mod.act a₂ u), ?_⟩
    show mod.add (mod.act a₁ m₁) (mod.act a₂ m₂) =
      mod.dM (mod.add (mod.act v m₁) (mod.act a₂ u))
    rw [mod.dM_add (mod.act v m₁) (mod.act a₂ u), mod.dM_act v m₁, mod.dM_act a₂ u, hm₁, ha₂,
      mod_act_zero_right mod v, mod_act_zero_left mod u,
      f2_add_zero mod.toF2VecData (mod.act (H.d v) m₁),
      mod.zero_add (mod.act a₂ (mod.dM u)), ← hv', ← hu',
      mod.act_add_left a₁ a₂ m₁, mod.act_add_right a₂ m₁ m₂,
      f2_cancel_mid mod.toF2VecData (mod.act a₁ m₁) (mod.act a₂ m₁) (mod.act a₂ m₂)]

theorem part3 {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M) :
    (∀ m a b c,
      rightAssocHtpy (H := H) mod m (H.mul a b) c =
        mod.add (mod.act a (rightAssocHtpy (H := H) mod m b c))
          (rightAssocHtpy (H := H) mod (mod.act b m) a c)) ∧
    (∀ m a c, mod.dM m = mod.zero → H.d a = H.zero → H.d c = H.zero →
      HomEq mod.toF2VecData mod.dM
        (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c))) := by
  refine ⟨fun m a b c => ?_, fun m a c hm ha hc => ?_⟩
  · show mod.act (H.cup1 (H.mul a b) c) m =
      mod.add (mod.act a (mod.act (H.cup1 b c) m)) (mod.act (H.cup1 a c) (mod.act b m))
    rw [H.hirsch a b c, mod.act_add_left (H.mul a (H.cup1 b c)) (H.mul (H.cup1 a c) b) m,
      mod.act_mul a (H.cup1 b c) m, mod.act_mul (H.cup1 a c) b m]
  · refine ⟨mod.act (H.cup1 c a) m, ?_⟩
    show mod.add (mod.act c (mod.act a m)) (mod.act a (mod.act c m)) =
      mod.dM (mod.act (H.cup1 c a) m)
    rw [mod.dM_act (H.cup1 c a) m, hm, mod_act_zero_right mod (H.cup1 c a),
      f2_add_zero mod.toF2VecData (mod.act (H.d (H.cup1 c a)) m),
      hga_d_cup1_of_cycles H c a hc ha,
      mod.act_add_left (H.mul c a) (H.mul a c) m, mod.act_mul c a m, mod.act_mul a c m]

theorem part4 :
    witnessHGA.mul witnessX witnessY ≠ witnessHGA.mul witnessY witnessX ∧
    rightAct (regularLeftMod witnessHGA.toDGAlgF2)
        (rightAct (regularLeftMod witnessHGA.toDGAlgF2) witnessHGA.one witnessX) witnessY ≠
      rightAct (regularLeftMod witnessHGA.toDGAlgF2) witnessHGA.one
        (witnessHGA.mul witnessX witnessY) ∧
    rightAssocHtpy (H := witnessHGA) (regularLeftMod witnessHGA.toDGAlgF2)
        witnessHGA.one witnessX witnessY = witnessW ∧
    HomEq (regularLeftMod witnessHGA.toDGAlgF2).toF2VecData
      (regularLeftMod witnessHGA.toDGAlgF2).dM
      (rightAct (regularLeftMod witnessHGA.toDGAlgF2)
        (rightAct (regularLeftMod witnessHGA.toDGAlgF2) witnessHGA.one witnessX) witnessY)
      (rightAct (regularLeftMod witnessHGA.toDGAlgF2) witnessHGA.one
        (witnessHGA.mul witnessX witnessY)) := by
  refine ⟨?_, ?_, rfl, ⟨witnessW, rfl⟩⟩
  · intro h
    have h' := congrArg Vec5.z h
    change true = false at h'
    cases h'
  · intro h
    have h' := congrArg Vec5.z h
    change false = true at h'
    cases h'

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_196016.main := by
  exact ⟨fun H mod => Sol.part1 H mod, fun H mod => Sol.part2 H mod,
    fun H mod => Sol.part3 H mod, Sol.part4⟩
