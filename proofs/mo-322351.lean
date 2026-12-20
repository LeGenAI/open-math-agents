import OMAStatements.S_mo_322351
import Mathlib

namespace Sol

open OMA.S_mo_322351

/-! Elementary group algebra in a `Grp` -/

section GrpAlg

variable (G : Grp)

theorem g_inv_mul_cancel_left (a b : G.Carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem g_mul_inv_cancel_left (a b : G.Carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem g_mul_left_cancel {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  rw [← g_inv_mul_cancel_left G a b, h, g_inv_mul_cancel_left]

theorem g_inv_one : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

theorem g_inv_inv (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply g_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

theorem g_inv_mul_rev (a b : G.Carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply g_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, g_mul_inv_cancel_left, G.mul_inv]

theorem g_key1 (y x a : G.Carrier) :
    G.mul (G.inv (G.mul (G.inv y) x)) (G.mul (G.inv y) a) = G.mul (G.inv x) a := by
  rw [g_inv_mul_rev, g_inv_inv, G.mul_assoc, g_mul_inv_cancel_left]

theorem g_key2 (s a b : G.Carrier) :
    G.mul (G.inv (G.mul s (G.mul (G.mul (G.inv s) a) (G.inv b)))) a = b := by
  rw [g_inv_mul_rev, g_inv_mul_rev, g_inv_inv, G.mul_assoc, G.mul_assoc, G.inv_mul, G.mul_one]

end GrpAlg

/-! Generic list and extensionality helpers -/

theorem list_lift {α β : Type*} (Q : β → Prop) (P : α → β → Prop) (l : List α)
    (h : ∀ a, a ∈ l → ∃ b, Q b ∧ P a b) :
    ∃ m : List β, (∀ b, b ∈ m → Q b) ∧ ∀ a, a ∈ l → ∃ b, b ∈ m ∧ P a b := by
  induction l with
  | nil => exact ⟨[], fun b hb => by simp at hb, fun a ha => by simp at ha⟩
  | cons a l ih =>
    obtain ⟨b, hQ, hP⟩ := h a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨m, hm1, hm2⟩ := ih (fun a' ha' => h a' (List.mem_cons.2 (Or.inr ha')))
    refine ⟨b :: m, ?_, ?_⟩
    · intro b' hb'
      rcases List.mem_cons.1 hb' with hb' | hb'
      · rw [hb']
        exact hQ
      · exact hm1 b' hb'
    · intro a' ha'
      rcases List.mem_cons.1 ha' with ha' | ha'
      · rw [ha']
        exact ⟨b, List.mem_cons.2 (Or.inl rfl), hP⟩
      · obtain ⟨b'', hb'', hP''⟩ := hm2 a' ha'
        exact ⟨b'', List.mem_cons.2 (Or.inr hb''), hP''⟩

theorem finite_of_list {G : Grp} (K : Subgrp G) (l : List G.Carrier)
    (h : ∀ x, K.mem x → x ∈ l) : IsFiniteSubgrp K := by
  classical
  refine ⟨l.filter (fun x => decide (K.mem x)), fun x => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hx => ⟨h x hx, hx⟩, fun hx => hx.2⟩

theorem subgrp_ext {G : Grp} {A B : Subgrp G} (h : ∀ x, A.mem x ↔ B.mem x) : A = B := by
  obtain ⟨m1, o1, mu1, i1⟩ := A
  obtain ⟨m2, o2, mu2, i2⟩ := B
  have hm : m1 = m2 := funext fun x => propext (h x)
  subst hm
  rfl

theorem fiber_ext {F G Q : Grp} {ψ : GrpHom F Q} {α : GrpHom G Q} {x y : FiberElem ψ α}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x with
  | mk f1 g1 c1 =>
    cases y with
    | mk f2 g2 c2 =>
      change f1 = f2 at h1
      change g1 = g2 at h2
      subst h1
      subst h2
      rfl

/-! Finite index and commensurability -/

theorem fi_mono {G : Grp} {A D D' : Subgrp G} (h : FiniteIndex A D)
    (hD : ∀ x, D.mem x → D'.mem x) : FiniteIndex A D' := by
  obtain ⟨reps, h1, h2⟩ := h
  refine ⟨reps, h1, fun a ha => ?_⟩
  obtain ⟨r, hr, hrd⟩ := h2 a ha
  exact ⟨r, hr, hD _ hrd⟩

theorem fi_of_keys {G : Grp} (A C D : Subgrp G) (keys : List G.Carrier)
    (hk : ∀ a, A.mem a → ∃ y, y ∈ keys ∧ C.mem (G.mul (G.inv y) a))
    (hD : ∀ x, A.mem x → C.mem x → D.mem x) : FiniteIndex A D := by
  classical
  obtain ⟨m, hm1, hm2⟩ := list_lift (fun x => A.mem x)
    (fun y x => (∃ x', A.mem x' ∧ C.mem (G.mul (G.inv y) x')) → C.mem (G.mul (G.inv y) x))
    keys (fun y _ => by
      by_cases hex : ∃ x', A.mem x' ∧ C.mem (G.mul (G.inv y) x')
      · obtain ⟨x', hx'A, hx'C⟩ := hex
        exact ⟨x', hx'A, fun _ => hx'C⟩
      · exact ⟨G.one, A.one_mem, fun h' => absurd h' hex⟩)
  refine ⟨m, hm1, fun a ha => ?_⟩
  obtain ⟨y, hy, hya⟩ := hk a ha
  obtain ⟨x, hx, hxP⟩ := hm2 y hy
  have hxC : C.mem (G.mul (G.inv y) x) := hxP ⟨a, ha, hya⟩
  have hxA : A.mem x := hm1 x hx
  have hC : C.mem (G.mul (G.inv (G.mul (G.inv y) x)) (G.mul (G.inv y) a)) :=
    C.mul_mem (C.inv_mem hxC) hya
  rw [g_key1] at hC
  exact ⟨x, hx, hD _ (A.mul_mem (A.inv_mem hxA) ha) hC⟩

theorem keys_trans {G : Grp} (P1 P2 P3 : G.Carrier → Prop) (R1 R2 : List G.Carrier)
    (h1 : ∀ a, P1 a → ∃ r, r ∈ R1 ∧ P2 (G.mul (G.inv r) a))
    (h2 : ∀ b, P2 b → ∃ r, r ∈ R2 ∧ P3 (G.mul (G.inv r) b)) :
    ∃ keys : List G.Carrier, ∀ a, P1 a → ∃ y, y ∈ keys ∧ P3 (G.mul (G.inv y) a) := by
  refine ⟨R1.flatMap (fun r1 => R2.map (fun r2 => G.mul r1 r2)), fun a ha => ?_⟩
  obtain ⟨r1, hr1, hq⟩ := h1 a ha
  obtain ⟨r2, hr2, hr⟩ := h2 _ hq
  refine ⟨G.mul r1 r2, List.mem_flatMap.2 ⟨r1, hr1, List.mem_map.2 ⟨r2, hr2, rfl⟩⟩, ?_⟩
  rw [g_inv_mul_rev, G.mul_assoc]
  exact hr

theorem comm_refl {G : Grp} (A : Subgrp G) : Commensurable A A := by
  have h : FiniteIndex A (subgrpInter A A) := by
    refine fi_of_keys A A (subgrpInter A A) [G.one] (fun a ha => ?_) (fun x h1 h2 => ⟨h1, h2⟩)
    refine ⟨G.one, List.mem_singleton.2 rfl, ?_⟩
    rw [g_inv_one, G.one_mul]
    exact ha
  exact ⟨h, h⟩

theorem comm_symm {G : Grp} {A B : Subgrp G} (h : Commensurable A B) : Commensurable B A := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fi_mono h2 ?_, fi_mono h1 ?_⟩
  · intro x hx
    exact ⟨hx.2, hx.1⟩
  · intro x hx
    exact ⟨hx.2, hx.1⟩

theorem comm_trans {G : Grp} {A B C : Subgrp G} (h1 : Commensurable A B)
    (h2 : Commensurable B C) : Commensurable A C := by
  obtain ⟨⟨R1, -, hR1⟩, ⟨R1', -, hR1'⟩⟩ := h1
  obtain ⟨⟨R2, -, hR2⟩, ⟨R2', -, hR2'⟩⟩ := h2
  constructor
  · obtain ⟨keys, hkeys⟩ := keys_trans A.mem B.mem C.mem R1 R2
      (fun a ha => by
        obtain ⟨r, hr, h⟩ := hR1 a ha
        exact ⟨r, hr, h.2⟩)
      (fun b hb => by
        obtain ⟨r, hr, h⟩ := hR2 b hb
        exact ⟨r, hr, h.2⟩)
    exact fi_of_keys A C (subgrpInter A C) keys hkeys (fun x hA hC => ⟨hA, hC⟩)
  · obtain ⟨keys, hkeys⟩ := keys_trans C.mem B.mem A.mem R2' R1'
      (fun c hc => by
        obtain ⟨r, hr, h⟩ := hR2' c hc
        exact ⟨r, hr, h.1⟩)
      (fun b hb => by
        obtain ⟨r, hr, h⟩ := hR1' b hb
        exact ⟨r, hr, h.1⟩)
    exact fi_of_keys C A (subgrpInter A C) keys hkeys (fun x hC hA => ⟨hA, hC⟩)

theorem fi_image {G Q : Grp} (π : GrpHom G Q) (A D : Subgrp G) (h : FiniteIndex A D) :
    FiniteIndex (subgrpImage π A) (subgrpImage π D) := by
  obtain ⟨reps, h1, h2⟩ := h
  refine ⟨reps.map π.toFun, ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
    exact ⟨x, h1 x hx, hxr⟩
  · intro y hy
    obtain ⟨a, ha, hay⟩ := hy
    obtain ⟨r, hr, hd⟩ := h2 a ha
    refine ⟨π.toFun r, List.mem_map.2 ⟨r, hr, rfl⟩, G.mul (G.inv r) a, hd, ?_⟩
    rw [π.map_mul, π.map_inv, hay]

theorem comm_image {G Q : Grp} (π : GrpHom G Q) (A B : Subgrp G) (h : Commensurable A B) :
    Commensurable (subgrpImage π A) (subgrpImage π B) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · apply fi_mono (fi_image π A (subgrpInter A B) h1)
    intro y hy
    obtain ⟨x, ⟨hA, hB⟩, hxy⟩ := hy
    exact ⟨⟨x, hA, hxy⟩, ⟨x, hB, hxy⟩⟩
  · apply fi_mono (fi_image π B (subgrpInter A B) h2)
    intro y hy
    obtain ⟨x, ⟨hA, hB⟩, hxy⟩ := hy
    exact ⟨⟨x, hA, hxy⟩, ⟨x, hB, hxy⟩⟩

theorem keys_pullback {G Q : Grp} (π : GrpHom G Q) (hK : IsFiniteSubgrp (kerHom π))
    (A B : Subgrp G) (E : Subgrp Q)
    (h : FiniteIndex (subgrpImage π A) E) (hE : ∀ y, E.mem y → (subgrpImage π B).mem y) :
    FiniteIndex A (subgrpInter A B) := by
  obtain ⟨R, hR1, hR2⟩ := h
  obtain ⟨Kl, hKl⟩ := hK
  obtain ⟨S, -, hS⟩ := list_lift (fun _ => True) (fun r s => π.toFun s = r) R
    (fun r hr => by
      obtain ⟨s, -, hs⟩ := hR1 r hr
      exact ⟨s, trivial, hs⟩)
  refine fi_of_keys A B (subgrpInter A B) (S.flatMap (fun s => Kl.map (fun k => G.mul s k)))
    (fun a ha => ?_) (fun x hA hB => ⟨hA, hB⟩)
  obtain ⟨r, hr, hrE⟩ := hR2 (π.toFun a) ⟨a, ha, rfl⟩
  obtain ⟨b, hbB, hb⟩ := hE _ hrE
  obtain ⟨s, hs, hsr0⟩ := hS r hr
  have hsr : π.toFun s = r := hsr0
  have hk : π.toFun (G.mul (G.mul (G.inv s) a) (G.inv b)) = Q.one := by
    rw [π.map_mul, π.map_mul, π.map_inv, π.map_inv, hsr, hb, Q.mul_inv]
  have hkm : G.mul (G.mul (G.inv s) a) (G.inv b) ∈ Kl := (hKl _).1 hk
  refine ⟨G.mul s (G.mul (G.mul (G.inv s) a) (G.inv b)),
    List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨_, hkm, rfl⟩⟩, ?_⟩
  rw [g_key2]
  exact hbB

theorem comm_reflect {G Q : Grp} (π : GrpHom G Q) (hK : IsFiniteSubgrp (kerHom π))
    (A B : Subgrp G) (h : Commensurable (subgrpImage π A) (subgrpImage π B)) :
    Commensurable A B := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨keys_pullback π hK A B _ h1 (fun y hy => hy.2), ?_⟩
  have h3 := keys_pullback π hK B A _ h2 (fun y hy => hy.1)
  apply fi_mono h3
  intro x hx
  exact ⟨hx.2, hx.1⟩

theorem comm_iff {G Q : Grp} (π : GrpHom G Q) (hK : IsFiniteSubgrp (kerHom π))
    (A B : Subgrp G) :
    Commensurable A B ↔ Commensurable (subgrpImage π A) (subgrpImage π B) :=
  ⟨comm_image π A B, comm_reflect π hK A B⟩

/-! Compactness -/

theorem compact_translate (F : TopGrp) (K : Subgrp F.grp) (hK : IsCompactSubgrp F K)
    (f : F.grp.Carrier) (C : (F.grp.Carrier → Prop) → Prop) (hC : ∀ U, C U → F.isOpen U)
    (hcov : ∀ x, K.mem x → ∃ U, C U ∧ U (F.grp.mul f x)) :
    ∃ sub : List (F.grp.Carrier → Prop), (∀ U, U ∈ sub → C U) ∧
      ∀ x, K.mem x → ∃ U, U ∈ sub ∧ U (F.grp.mul f x) := by
  obtain ⟨sub', hsub'1, hsub'2⟩ := hK
    (fun V => ∃ U, C U ∧ V = fun x => U (F.grp.mul f x))
    (fun V hV => by
      obtain ⟨U, hU, hVU0⟩ := hV
      have hVU : V = fun x => U (F.grp.mul f x) := hVU0
      rw [hVU]
      exact F.isOpen_leftMul f U (hC U hU))
    (fun x hx => by
      obtain ⟨U, hU, hUx⟩ := hcov x hx
      exact ⟨fun y => U (F.grp.mul f y), ⟨U, hU, rfl⟩, hUx⟩)
  obtain ⟨sub, hs1, hs2⟩ := list_lift C (fun V U => V = fun x => U (F.grp.mul f x)) sub'
    (fun V hV => hsub'1 V hV)
  refine ⟨sub, hs1, fun x hx => ?_⟩
  obtain ⟨V, hV, hVx⟩ := hsub'2 x hx
  obtain ⟨U, hU, hVU0⟩ := hs2 V hV
  have hVU : V = fun x => U (F.grp.mul f x) := hVU0
  rw [hVU] at hVx
  exact ⟨U, hU, hVx⟩

theorem compact_union (F : TopGrp) (K : Subgrp F.grp) (hK : IsCompactSubgrp F K)
    (C : (F.grp.Carrier → Prop) → Prop) (hC : ∀ U, C U → F.isOpen U)
    (fs : List F.grp.Carrier)
    (h : ∀ f, f ∈ fs → ∀ x, K.mem x → ∃ U, C U ∧ U (F.grp.mul f x)) :
    ∃ sub : List (F.grp.Carrier → Prop), (∀ U, U ∈ sub → C U) ∧
      ∀ f, f ∈ fs → ∀ x, K.mem x → ∃ U, U ∈ sub ∧ U (F.grp.mul f x) := by
  induction fs with
  | nil => exact ⟨[], fun U hU => by simp at hU, fun f hf => by simp at hf⟩
  | cons f fs ih =>
    obtain ⟨s1, hs1, hs1'⟩ :=
      compact_translate F K hK f C hC (h f (List.mem_cons.2 (Or.inl rfl)))
    obtain ⟨s2, hs2, hs2'⟩ := ih (fun g hg => h g (List.mem_cons.2 (Or.inr hg)))
    refine ⟨s1 ++ s2, fun U hU => ?_, fun g hg x hx => ?_⟩
    · rcases List.mem_append.1 hU with hU | hU
      · exact hs1 U hU
      · exact hs2 U hU
    · rcases List.mem_cons.1 hg with hg | hg
      · rw [hg]
        obtain ⟨U, hU, hUx⟩ := hs1' x hx
        exact ⟨U, List.mem_append.2 (Or.inl hU), hUx⟩
      · obtain ⟨U, hU, hUx⟩ := hs2' g hg x hx
        exact ⟨U, List.mem_append.2 (Or.inr hU), hUx⟩

theorem part3 (F G Q : TopGrp) (τ : ContGrpHom F G) (α : ContGrpHom G Q)
    (hτ : Function.Surjective τ.hom.toFun) (hK : IsCompactSubgrp F (kerHom τ.hom))
    (hα : IsFiniteSubgrp (kerHom α.hom)) :
    IsCompactSubgrp F (kerHom (compContHom α τ).hom) := by
  obtain ⟨Kl, hKl⟩ := hα
  obtain ⟨fs, hfs1, hfs⟩ := list_lift (fun f => α.hom.toFun (τ.hom.toFun f) = Q.grp.one)
    (fun k f => τ.hom.toFun f = k) Kl
    (fun k hk => by
      obtain ⟨f, hf⟩ := hτ k
      refine ⟨f, ?_, hf⟩
      show α.hom.toFun (τ.hom.toFun f) = Q.grp.one
      rw [hf]
      exact (hKl k).2 hk)
  intro C hC hcov
  have hcov' : ∀ f, f ∈ fs → ∀ x, (kerHom τ.hom).mem x → ∃ U, C U ∧ U (F.grp.mul f x) := by
    intro f hf x hx
    apply hcov
    show α.hom.toFun (τ.hom.toFun (F.grp.mul f x)) = Q.grp.one
    have hx' : τ.hom.toFun x = G.grp.one := hx
    rw [τ.hom.map_mul, hx', G.grp.mul_one]
    exact hfs1 f hf
  obtain ⟨sub, hsub1, hsub2⟩ := compact_union F (kerHom τ.hom) hK C hC fs hcov'
  refine ⟨sub, hsub1, fun y hy => ?_⟩
  have hy' : α.hom.toFun (τ.hom.toFun y) = Q.grp.one := hy
  obtain ⟨f, hf, hfy0⟩ := hfs _ ((hKl _).1 hy')
  have hfy : τ.hom.toFun f = τ.hom.toFun y := hfy0
  have hker : (kerHom τ.hom).mem (F.grp.mul (F.grp.inv f) y) := by
    show τ.hom.toFun (F.grp.mul (F.grp.inv f) y) = G.grp.one
    rw [τ.hom.map_mul, τ.hom.map_inv, hfy, G.grp.inv_mul]
  obtain ⟨U, hU, hUx⟩ := hsub2 f hf _ hker
  rw [g_mul_inv_cancel_left] at hUx
  exact ⟨U, hU, hUx⟩

/-! Fibre products -/

theorem part4a (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q)
    (hα : IsFiniteSubgrp (kerHom α.hom)) :
    IsFiniteSubgrp (kerHom (fiberProdProj1 ψ α).hom) := by
  obtain ⟨Kl, hKl⟩ := hα
  obtain ⟨m, -, hm⟩ := list_lift (fun _ => True)
    (fun k (x : FiberElem ψ.hom α.hom) => x.fst = F.grp.one ∧ x.snd = k) Kl
    (fun k hk => by
      have hc : ψ.hom.toFun F.grp.one = α.hom.toFun k := by
        rw [ψ.hom.map_one]
        exact ((hKl k).2 hk).symm
      exact ⟨⟨F.grp.one, k, hc⟩, trivial, rfl, rfl⟩)
  refine finite_of_list _ m (fun x hx => ?_)
  have hx1 : x.fst = F.grp.one := hx
  have hx2 : α.hom.toFun x.snd = Q.grp.one := by
    rw [← x.compat, hx1, ψ.hom.map_one]
  obtain ⟨y, hy, hy12⟩ := hm x.snd ((hKl _).1 hx2)
  have hy1 : y.fst = F.grp.one := hy12.1
  have hy2 : y.snd = x.snd := hy12.2
  have hyx : y = x := fiber_ext (hy1.trans hx1.symm) hy2
  rw [← hyx]
  exact hy

theorem part4b (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q)
    (hψ : IsCompactSubgrp F (kerHom ψ.hom)) :
    IsCompactSubgrp (fiberProdTopGrp ψ α) (kerHom (fiberProdProj2 ψ α).hom) := by
  intro C hC hcov
  obtain ⟨sub', hsub'1, hsub'2⟩ := hψ
    (fun U => F.isOpen U ∧ ∃ W, C W ∧ ∃ V : G.grp.Carrier → Prop, V G.grp.one ∧
        ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y)
    (fun U hU => hU.1)
    (fun f hf => by
      have hc : ψ.hom.toFun f = α.hom.toFun G.grp.one := by
        rw [α.hom.map_one]
        exact hf
      obtain ⟨W, hW, hWx⟩ := hcov ⟨f, G.grp.one, hc⟩ rfl
      obtain ⟨U, V, hU, _, hUf, hV1, hsub⟩ := hC W hW ⟨f, G.grp.one, hc⟩ hWx
      exact ⟨U, ⟨hU, W, hW, V, hV1, hsub⟩, hUf⟩)
  obtain ⟨sub, hsub1, hsub2⟩ := list_lift C
    (fun U W => ∃ V : G.grp.Carrier → Prop, V G.grp.one ∧
        ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y)
    sub' (fun U hU => (hsub'1 U hU).2)
  refine ⟨sub, hsub1, fun x hx => ?_⟩
  have hx2 : x.snd = G.grp.one := hx
  have hx1 : ψ.hom.toFun x.fst = Q.grp.one := by
    rw [x.compat, hx2, α.hom.map_one]
  obtain ⟨U, hU, hUx⟩ := hsub'2 x.fst hx1
  obtain ⟨W, hW, V, hV1, hWsub⟩ := hsub2 U hU
  have hVx : V x.snd := by
    rw [hx2]
    exact hV1
  exact ⟨W, hW, hWsub x hUx hVx⟩

theorem part4c (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q)
    (hψ : Function.Surjective ψ.hom.toFun) :
    Function.Surjective (fiberProdProj2 ψ α).hom.toFun := by
  intro g
  obtain ⟨f, hf⟩ := hψ (α.hom.toFun g)
  exact ⟨⟨f, g, hf⟩, rfl⟩

/-! Equivalence of the two definitions -/

theorem part5 (C : QModel → Prop) (G Q : TopGrp) (α : ContGrpHom G Q) (Γ : Subgrp G.grp)
    (hC : ClosedUnderFiniteFiberLifts C) (hα : Function.Surjective α.hom.toFun)
    (hK : IsFiniteSubgrp (kerHom α.hom)) :
    IsArithmeticDef1 C G Γ ↔ IsArithmeticDef2 C α Γ := by
  constructor
  · rintro ⟨M, τ, hM, hτ, hcpt, hcomm⟩
    have hsurj : Function.Surjective (compContHom α τ).hom.toFun := by
      intro q
      obtain ⟨g, hg⟩ := hα q
      obtain ⟨f, hf⟩ := hτ g
      refine ⟨f, ?_⟩
      show α.hom.toFun (τ.hom.toFun f) = q
      rw [hf, hg]
    have heq : subgrpImage (compContHom α τ).hom M.arith =
        subgrpImage α.hom (subgrpImage τ.hom M.arith) := by
      apply subgrp_ext
      intro y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨τ.hom.toFun x, ⟨x, hx, rfl⟩, hxy⟩
      · intro hy
        obtain ⟨z, ⟨x, hx, hxz⟩, hzy⟩ := hy
        refine ⟨x, hx, ?_⟩
        show α.hom.toFun (τ.hom.toFun x) = y
        rw [hxz, hzy]
    have h2 : Commensurable (subgrpImage α.hom (subgrpImage τ.hom M.arith))
        (subgrpImage α.hom Γ) := comm_image α.hom _ _ hcomm
    rw [← heq] at h2
    exact ⟨M, compContHom α τ, hM, hsurj, part3 M.grp G Q τ α hτ hcpt hK, h2⟩
  · rintro ⟨M, τ, hM, hτ, hcpt, hcomm⟩
    have heq : subgrpImage α.hom (subgrpImage (fiberProdProj2 τ α).hom
        (subgrpPreimage (fiberProdProj1 τ α).hom M.arith)) = subgrpImage τ.hom M.arith := by
      apply subgrp_ext
      intro y
      constructor
      · intro hy
        obtain ⟨z, ⟨x, hx, hxz⟩, hzy⟩ := hy
        have hxz' : x.snd = z := hxz
        refine ⟨x.fst, hx, ?_⟩
        rw [x.compat, hxz', hzy]
      · intro hy
        obtain ⟨f, hf, hfy⟩ := hy
        obtain ⟨g, hg⟩ := hα (τ.hom.toFun f)
        refine ⟨g, ⟨⟨f, g, hg.symm⟩, hf, rfl⟩, ?_⟩
        rw [hg, hfy]
    have h1 : Commensurable (subgrpImage α.hom (subgrpImage (fiberProdProj2 τ α).hom
        (subgrpPreimage (fiberProdProj1 τ α).hom M.arith))) (subgrpImage α.hom Γ) := by
      rw [heq]
      exact hcomm
    have h3 : Commensurable (subgrpImage (fiberProdProj2 τ α).hom
        (subgrpPreimage (fiberProdProj1 τ α).hom M.arith)) Γ :=
      (comm_iff α.hom hK _ _).2 h1
    exact ⟨⟨fiberProdTopGrp τ α, subgrpPreimage (fiberProdProj1 τ α).hom M.arith⟩,
      fiberProdProj2 τ α, hC M G Q τ α hM hτ hα hK, part4c M.grp G Q τ α hτ,
      part4b M.grp G Q τ α hcpt, h3⟩

/-! The infinite-centre obstruction -/

theorem int_list_bound (l : List ℤ) : ∃ n : ℤ, n ∉ l := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset l.toFinset
  exact ⟨n, fun h => hn (List.mem_toFinset.2 h)⟩

theorem part6 (G0 : Grp) (Γ0 : Subgrp G0) :
    ¬ IsFiniteSubgrp (kerHom (intProdProj G0)) ∧
      subgrpImage (intProdProj G0) (fullLiftSubgrp Γ0) =
        subgrpImage (intProdProj G0) (zeroLiftSubgrp Γ0) ∧
      ¬ Commensurable (fullLiftSubgrp Γ0) (zeroLiftSubgrp Γ0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨elems, h⟩
    obtain ⟨n, hn⟩ := int_list_bound (elems.map (fun x : ℤ × G0.Carrier => x.1))
    apply hn
    have hmem : ((n, G0.one) : ℤ × G0.Carrier) ∈ elems := (h (n, G0.one)).1 rfl
    exact List.mem_map.2 ⟨(n, G0.one), hmem, rfl⟩
  · apply subgrp_ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨((0 : ℤ), (x : ℤ × G0.Carrier).2), ⟨rfl, hx⟩, hxy⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, hx.2, hxy⟩
  · rintro ⟨⟨reps, -, h⟩, -⟩
    obtain ⟨n, hn⟩ := int_list_bound (reps.map (fun x : ℤ × G0.Carrier => x.1))
    apply hn
    have hmem : (fullLiftSubgrp Γ0).mem ((n, G0.one) : ℤ × G0.Carrier) := Γ0.one_mem
    obtain ⟨r, hr, hrm⟩ := h _ hmem
    have h0 : -(r : ℤ × G0.Carrier).1 + n = 0 := hrm.2.1
    have hrn : (r : ℤ × G0.Carrier).1 = n := by omega
    exact List.mem_map.2 ⟨r, hr, hrn⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_322351.main := by
  refine ⟨fun G => ⟨fun A => Sol.comm_refl A, fun A B h => Sol.comm_symm h,
      fun A B C h1 h2 => Sol.comm_trans h1 h2⟩,
    fun G Q π A B => ⟨Sol.comm_image π A B, fun hK => Sol.comm_iff π hK A B⟩,
    fun F G Q τ α hτ hK hα => Sol.part3 F G Q τ α hτ hK hα,
    fun F G Q ψ α hψ hα => ⟨Sol.part4a F G Q ψ α hα, Sol.part4b F G Q ψ α hψ,
      fun hs => Sol.part4c F G Q ψ α hs⟩,
    fun C G Q α Γ hC hα hK => Sol.part5 C G Q α Γ hC hα hK,
    fun G0 Γ0 => Sol.part6 G0 Γ0⟩
