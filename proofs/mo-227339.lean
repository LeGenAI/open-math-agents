import OMAStatements.S_mo_227339

namespace Sol

open OMA.S_mo_227339

/-- Extensionality for Galois modules: carrier, operations and action determine the module. -/
theorem mod_ext {G : GaloisGroup} (M N : GaloisAbModule G) (hC : M.Carrier = N.Carrier)
    (h0 : HEq M.zero N.zero) (hadd : HEq M.add N.add) (hneg : HEq M.neg N.neg)
    (hact : HEq M.act N.act) : M = N := by
  obtain ⟨C, z, a, n, _, _, _, _, _, _, _, ac, _, _, _, _, _⟩ := M
  obtain ⟨C', z', a', n', _, _, _, _, _, _, _, ac', _, _, _, _, _⟩ := N
  change C = C' at hC
  subst hC
  change HEq z z' at h0
  change HEq a a' at hadd
  change HEq n n' at hneg
  change HEq ac ac' at hact
  obtain rfl := eq_of_heq h0
  obtain rfl := eq_of_heq hadd
  obtain rfl := eq_of_heq hneg
  obtain rfl := eq_of_heq hact
  rfl

/-- Extensionality for 1-motives. -/
theorem mot_ext {G : GaloisGroup} (M N : OneMotive G) (hX : M.X = N.X) (hA : M.A = N.A)
    (hu : HEq M.u.toFun N.u.toFun) : M = N := by
  obtain ⟨X, A, ⟨f, _, _, _, _⟩⟩ := M
  obtain ⟨X', A', ⟨f', _, _, _, _⟩⟩ := N
  change X = X' at hX
  change A = A' at hA
  subst hX
  subst hA
  change HEq f f' at hu
  obtain rfl := eq_of_heq hu
  rfl

/-- Extensionality for quadratic characters. -/
theorem qc_ext {G : GaloisGroup} (a b : QuadChar G) (h : a.val = b.val) : a = b := by
  obtain ⟨va, _, _⟩ := a
  obtain ⟨vb, _, _⟩ := b
  change va = vb at h
  subst h
  rfl

theorem mul_self {G : GaloisGroup} (χ : QuadChar G) :
    QuadChar.mul χ χ = QuadChar.triv G := by
  apply qc_ext
  funext g
  show xor (χ.val g) (χ.val g) = false
  cases χ.val g <;> rfl

theorem mul_val {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (g : G.Carrier) :
    (QuadChar.mul χ₁ χ₂).val g = xor (χ₁.val g) (χ₂.val g) := rfl

theorem neg_eq {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) :
    (twistAbModule χ M).neg = M.neg := rfl

theorem act_ff {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) (g : G.Carrier)
    (x : M.Carrier) (h : χ.val g = false) : (twistAbModule χ M).act g x = M.act g x := by
  change (match χ.val g with | true => M.neg (M.act g x) | false => M.act g x) = M.act g x
  revert h
  cases χ.val g <;> intro h
  · rfl
  · exact absurd h (by decide)

theorem act_tt {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) (g : G.Carrier)
    (x : M.Carrier) (h : χ.val g = true) :
    (twistAbModule χ M).act g x = M.neg (M.act g x) := by
  change (match χ.val g with | true => M.neg (M.act g x) | false => M.act g x) =
    M.neg (M.act g x)
  revert h
  cases χ.val g <;> intro h
  · exact absurd h (by decide)
  · rfl

theorem twist_triv {G : GaloisGroup} (M : GaloisAbModule G) :
    twistAbModule (QuadChar.triv G) M = M :=
  mod_ext _ _ rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun g => funext fun x => act_ff (QuadChar.triv G) M g x rfl))

theorem twist_twist {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : GaloisAbModule G) :
    twistAbModule χ₂ (twistAbModule χ₁ M) = twistAbModule (QuadChar.mul χ₁ χ₂) M := by
  refine mod_ext _ _ rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_)
  funext g x
  have hm := mul_val χ₁ χ₂ g
  cases h1 : χ₁.val g <;> cases h2 : χ₂.val g <;> rw [h1, h2] at hm
  · rw [act_ff χ₂ (twistAbModule χ₁ M) g x h2, act_ff χ₁ M g x h1, act_ff _ M g x hm]
  · rw [act_tt χ₂ (twistAbModule χ₁ M) g x h2, act_ff χ₁ M g x h1, act_tt _ M g x hm, neg_eq]
  · rw [act_ff χ₂ (twistAbModule χ₁ M) g x h2, act_tt χ₁ M g x h1, act_tt _ M g x hm]
  · rw [act_tt χ₂ (twistAbModule χ₁ M) g x h2, act_tt χ₁ M g x h1, act_ff _ M g x hm, neg_eq, M.neg_neg]

theorem item3 {G : GaloisGroup} (M : OneMotive G) :
    twistOneMotive (QuadChar.triv G) M = M :=
  mot_ext _ _ (twist_triv M.X) (twist_triv M.A) HEq.rfl

theorem item4 {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : OneMotive G) :
    twistOneMotive χ₂ (twistOneMotive χ₁ M) = twistOneMotive (QuadChar.mul χ₁ χ₂) M :=
  mot_ext _ _ (twist_twist χ₁ χ₂ M.X) (twist_twist χ₁ χ₂ M.A) HEq.rfl

theorem item5 {G : GaloisGroup} (χ : QuadChar G) (M : OneMotive G) :
    twistOneMotive χ (twistOneMotive χ M) = M := by
  rw [item4, mul_self, item3]

theorem neg_of_two {G : GaloisGroup} (M : GaloisAbModule G) (a : M.Carrier)
    (h : M.add a a = M.zero) : M.neg a = a := by
  calc M.neg a = M.add M.zero (M.neg a) := (M.zero_add _).symm
    _ = M.add (M.add a a) (M.neg a) := by rw [h]
    _ = M.add a (M.add a (M.neg a)) := M.add_assoc _ _ _
    _ = M.add a M.zero := by rw [M.add_neg]
    _ = M.add M.zero a := M.add_comm _ _
    _ = a := M.zero_add _

theorem two_tors {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) (g : G.Carrier)
    (a : M.Carrier) (h : M.add a a = M.zero) : (twistAbModule χ M).act g a = M.act g a := by
  have h2 : M.add (M.act g a) (M.act g a) = M.zero := by
    rw [← M.act_add, h, M.act_zero]
  cases hv : χ.val g
  · exact act_ff χ M g a hv
  · rw [act_tt χ M g a hv]
    exact neg_of_two M _ h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_227339.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G χ M
    rfl
  · intro G χ M N P ψ φ
    rfl
  · intro G M
    exact Sol.item3 M
  · intro G χ₁ χ₂ M
    exact Sol.item4 χ₁ χ₂ M
  · intro G χ M
    exact Sol.item5 χ M
  · intro G χ M g hg
    exact ⟨fun x => Sol.act_ff χ M.X g x hg, fun a => Sol.act_ff χ M.A g a hg⟩
  · intro G χ M g
    exact ⟨fun a ha => Sol.two_tors χ M.A g a ha, fun x hx => Sol.two_tors χ M.X g x hx⟩
