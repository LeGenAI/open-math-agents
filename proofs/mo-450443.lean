import OMAStatements.S_mo_450443
import Mathlib.Tactic.Common
import Mathlib.Tactic.SplitIfs

namespace Sol

open OMA.S_mo_450443

theorem fidx {α : Type} {m : ℕ} (f : Fin m → α) {a b : ℕ} {ha : a < m} {hb : b < m}
    (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h
  rfl

-- The suffix-product map

theorem spa_zero_eq (M : MonoidOps) (n : ℕ) (f : Fin (n + 1) → M.Carrier) (d : ℕ)
    (hd : d ≤ n) (h0 : d = 0) : suffixProdAux M n f d hd = f ⟨n, by omega⟩ := by
  subst h0
  first
    | rfl
    | simp only [suffixProdAux]

theorem spa_succ_eq (M : MonoidOps) (n : ℕ) (f : Fin (n + 1) → M.Carrier) (d e : ℕ)
    (hd : d ≤ n) (he : e ≤ n) (h : d = e + 1) :
    suffixProdAux M n f d hd = M.mul (f ⟨n - (e + 1), by omega⟩) (suffixProdAux M n f e he) := by
  subst h
  first
    | rfl
    | simp only [suffixProdAux]

theorem phi_last (M : MonoidOps) (n : ℕ) (f : Fin (n + 1) → M.Carrier) (k : ℕ) (hk : k = n) :
    dlToMilnor M n f ⟨k, by omega⟩ = f ⟨k, by omega⟩ := by
  simp only [dlToMilnor]
  rw [spa_zero_eq M n f (n - k) _ (by omega)]
  exact fidx f hk.symm

theorem phi_succ (M : MonoidOps) (n : ℕ) (f : Fin (n + 1) → M.Carrier) (k : ℕ) (hk : k < n) :
    dlToMilnor M n f ⟨k, by omega⟩ =
      M.mul (f ⟨k, by omega⟩) (dlToMilnor M n f ⟨k + 1, by omega⟩) := by
  simp only [dlToMilnor]
  rw [spa_succ_eq M n f (n - k) (n - (k + 1)) _ (by omega) (by omega)]
  congr 1
  exact fidx f (by omega)

theorem phi_eq (M : MonoidOps) (n : ℕ) (f P : Fin (n + 1) → M.Carrier)
    (hlast : P ⟨n, by omega⟩ = f ⟨n, by omega⟩)
    (hstep : ∀ k (hk : k < n),
      P ⟨k, by omega⟩ = M.mul (f ⟨k, by omega⟩) (P ⟨k + 1, by omega⟩)) :
    dlToMilnor M n f = P := by
  have key : ∀ j k (hk : k < n + 1), n - k = j → dlToMilnor M n f ⟨k, hk⟩ = P ⟨k, hk⟩ := by
    intro j
    induction j with
    | zero =>
      intro k hk hj
      rw [phi_last M n f k (by omega)]
      have hkn : k = n := by omega
      rw [fidx f (hb := (show n < n + 1 by omega)) hkn, fidx P (hb := (show n < n + 1 by omega)) hkn]
      exact hlast.symm
    | succ j ih =>
      intro k hk hj
      rw [phi_succ M n f k (by omega), hstep k (by omega), ih (k + 1) (by omega) (by omega)]
  funext k
  exact key _ k.val k.isLt rfl

theorem phi1_0 (M : MonoidOps) (f : Fin 2 → M.Carrier) :
    dlToMilnor M 1 f ⟨0, by decide⟩ = M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  first
    | rfl
    | ((rw [phi_succ M 1 f 0 (by decide)]) <;> exact congrArg _ (phi_last M 1 f 1 rfl))

theorem phi1_1 (M : MonoidOps) (f : Fin 2 → M.Carrier) :
    dlToMilnor M 1 f ⟨1, by decide⟩ = f ⟨1, by decide⟩ :=
  phi_last M 1 f 1 rfl

-- Pillar 1

theorem p1_faces (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : i.val < j.val) (f : Fin (n + 3) → M.Carrier) :
    dlFace M n i (dlFace M (n + 1) j f) =
      dlFace M n ⟨j.val - 1, by omega⟩ (dlFace M (n + 1) ⟨i.val, by omega⟩ f) ∧
    milnorFace M n i (milnorFace M (n + 1) j f) =
      milnorFace M n ⟨j.val - 1, by omega⟩ (milnorFace M (n + 1) ⟨i.val, by omega⟩ f) := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlFace]
    split_ifs <;> first
      | rfl
      | omega
      | exact M.mul_assoc _ _ _
      | exact (M.mul_assoc _ _ _).symm
      | exact fidx _ (by omega)
  · funext k
    obtain ⟨k, hk⟩ := k
    simp only [milnorFace]
    split_ifs <;> first
      | rfl
      | omega
      | exact fidx _ (by omega)

theorem p1_degen (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlFace M n ⟨i.val, by omega⟩ (dlDegen M n i f) = f ∧
    dlFace M n ⟨i.val + 1, by omega⟩ (dlDegen M n i f) = f ∧
    milnorFace M n ⟨i.val, by omega⟩ (milnorDegen M n i f) = f ∧
    milnorFace M n ⟨i.val + 1, by omega⟩ (milnorDegen M n i f) = f := by
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlFace, dlDegen, milnorFace, milnorDegen]
    split_ifs <;> first
      | rfl
      | omega
      | exact M.mul_one _
      | exact M.one_mul _
      | exact fidx _ (by omega)
      | ((rw [M.mul_one]) <;> exact fidx _ (by omega))
      | ((rw [M.one_mul]) <;> exact fidx _ (by omega))

theorem p1_act (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h1 h2 : M.Carrier) :
    dlAct M n f M.one = f ∧
    dlAct M n (dlAct M n f h1) h2 = dlAct M n f (M.mul h1 h2) ∧
    milnorAct M n f M.one = f ∧
    milnorAct M n (milnorAct M n f h1) h2 = milnorAct M n f (M.mul h1 h2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlAct, milnorAct]
    (try split_ifs) <;> first
      | rfl
      | omega
      | exact M.mul_one _
      | exact M.mul_assoc _ _ _

theorem p1_face_act (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier)
    (h : M.Carrier) :
    dlFace M n i (dlAct M (n + 1) f h) = dlAct M n (dlFace M n i f) h ∧
    milnorFace M n i (milnorAct M (n + 1) f h) = milnorAct M n (milnorFace M n i f) h := by
  have hi := i.isLt
  refine ⟨?_, ?_⟩
  all_goals
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlFace, dlAct, milnorFace, milnorAct]
    (try split_ifs) <;> first
      | rfl
      | omega
      | exact M.mul_assoc _ _ _
      | exact (M.mul_assoc _ _ _).symm

theorem p1_degen_act (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier)
    (h : M.Carrier) :
    dlDegen M n i (dlAct M n f h) = dlAct M (n + 1) (dlDegen M n i f) h ∧
    milnorDegen M n i (milnorAct M n f h) = milnorAct M (n + 1) (milnorDegen M n i f) h := by
  have hi := i.isLt
  refine ⟨?_, ?_⟩
  all_goals
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlDegen, dlAct, milnorDegen, milnorAct]
    (try split_ifs) <;> first
      | rfl
      | omega
      | exact fidx _ (by omega)
      | (congr 1 <;> exact fidx _ (by omega))

theorem pillar1 : Pillar1SimplicialStructuresAndEquivariance := by
  unfold Pillar1SimplicialStructuresAndEquivariance
  exact ⟨p1_faces, p1_degen, p1_act, p1_face_act, p1_degen_act⟩

-- Pillar 2

theorem p2_act (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    dlToMilnor M n (dlAct M n f h) = milnorAct M n (dlToMilnor M n f) h := by
  apply phi_eq
  · simp only [milnorAct, dlAct]
    rw [phi_last M n f n rfl]
    (try split_ifs) <;> first
      | rfl
      | omega
  · intro k hk
    simp only [milnorAct, dlAct]
    rw [phi_succ M n f k hk]
    (try split_ifs) <;> first
      | omega
      | exact M.mul_assoc _ _ _

theorem p2_face (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) :
    dlToMilnor M n (dlFace M n i f) = milnorFace M n i (dlToMilnor M (n + 1) f) := by
  have hi := i.isLt
  apply phi_eq
  · simp only [milnorFace, dlFace]
    split_ifs <;> first
      | omega
      | exact phi_last M (n + 1) f (n + 1) rfl
      | (rw [phi_succ M (n + 1) f n (by omega), phi_last M (n + 1) f (n + 1) rfl])
  · intro k hk
    simp only [milnorFace, dlFace]
    split_ifs <;> first
      | omega
      | exact phi_succ M (n + 1) f k (by omega)
      | exact phi_succ M (n + 1) f (k + 1) (by omega)
      | ((rw [phi_succ M (n + 1) f k (by omega), phi_succ M (n + 1) f (k + 1) (by omega)]) <;> exact (M.mul_assoc _ _ _).symm)

theorem p2_degen (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    dlToMilnor M (n + 1) (dlDegen M n i f) = milnorDegen M n i (dlToMilnor M n f) := by
  have hi := i.isLt
  apply phi_eq
  · simp only [milnorDegen, dlDegen]
    split_ifs <;> first
      | omega
      | exact phi_last M n f (n + 1 - 1) (by omega)
  · intro k hk
    simp only [milnorDegen, dlDegen]
    split_ifs <;> first
      | omega
      | exact phi_succ M n f k (by omega)
      | ((rw [M.one_mul]) <;> exact fidx _ (by omega))
      | ((rw [phi_succ M n f (k - 1) (by omega)]) <;> congr 1 <;> exact fidx _ (by omega))

theorem pillar2 : Pillar2GeneralNStageComparisonFormula := by
  unfold Pillar2GeneralNStageComparisonFormula
  exact ⟨p2_act, p2_face, p2_degen, fun M f => ⟨phi1_0 M f, phi1_1 M f⟩⟩

-- Pillar 3

theorem g_cancel_right (G : GroupOps) (a b : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a b) (G.inv b) = a := by
  rw [G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.mul_one]

theorem g_cancel_right' (G : GroupOps) (a b : G.toMonoid.Carrier) :
    G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) b = a := by
  rw [G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]

theorem p3_left (G : GroupOps) (n : Nat) (f : Fin (n + 1) → G.toMonoid.Carrier) :
    milnorToDL G n (dlToMilnor G.toMonoid n f) = f := by
  funext k
  obtain ⟨k, hk⟩ := k
  simp only [milnorToDL]
  split_ifs with h
  · rw [phi_succ G.toMonoid n f k h]
    exact g_cancel_right G _ _
  · exact phi_last G.toMonoid n f k (by omega)

theorem p3_right (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) :
    dlToMilnor G.toMonoid n (milnorToDL G n x) = x := by
  apply phi_eq
  · simp only [milnorToDL]
    (try split_ifs) <;> first
      | rfl
      | omega
  · intro k hk
    simp only [milnorToDL]
    (try split_ifs) <;> first
      | omega
      | exact (g_cancel_right' G _ _).symm

theorem psi_of_phi (G : GroupOps) (n : Nat) (x f : Fin (n + 1) → G.toMonoid.Carrier)
    (h : dlToMilnor G.toMonoid n f = x) : milnorToDL G n x = f := by
  rw [← h]
  exact p3_left G n f

theorem psi_last (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) :
    milnorToDL G n x ⟨n, by omega⟩ = x ⟨n, by omega⟩ := by
  simp only [milnorToDL]
  (try split_ifs) <;> first
    | rfl
    | omega

theorem p3_act (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier)
    (h : G.toMonoid.Carrier) :
    milnorToDL G n (milnorAct G.toMonoid n x h) = dlAct G.toMonoid n (milnorToDL G n x) h := by
  apply psi_of_phi
  rw [p2_act, p3_right]

theorem p3_face (G : GroupOps) (n : Nat) (i : Fin (n + 2))
    (x : Fin (n + 2) → G.toMonoid.Carrier) :
    milnorToDL G n (milnorFace G.toMonoid n i x) =
      dlFace G.toMonoid n i (milnorToDL G (n + 1) x) := by
  apply psi_of_phi
  rw [p2_face, p3_right]

theorem p3_orbit (G : GroupOps) (n : Nat) (x y : Fin (n + 1) → G.toMonoid.Carrier) :
    (∃ h : G.toMonoid.Carrier, milnorAct G.toMonoid n x h = y) ↔
    dlBaseProj G.toMonoid n (milnorToDL G n x) = dlBaseProj G.toMonoid n (milnorToDL G n y) := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [p3_act]
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [dlBaseProj, dlAct]
    (try split_ifs) <;> first
      | rfl
      | omega
  · intro hb
    have hb' : ∀ k (hk : k < n),
        milnorToDL G n x ⟨k, by omega⟩ = milnorToDL G n y ⟨k, by omega⟩ :=
      fun k hk => congrFun hb ⟨k, hk⟩
    let c := G.toMonoid.mul (G.inv (x ⟨n, by omega⟩)) (y ⟨n, by omega⟩)
    have key : dlAct G.toMonoid n (milnorToDL G n x) c = milnorToDL G n y := by
      funext k
      obtain ⟨k, hk⟩ := k
      simp only [dlAct]
      split_ifs with h1
      · have e : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext h1
        rw [e, psi_last, psi_last]
        show G.toMonoid.mul (x ⟨n, _⟩)
          (G.toMonoid.mul (G.inv (x ⟨n, _⟩)) (y ⟨n, _⟩)) = y ⟨n, _⟩
        rw [← G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.one_mul]
      · exact hb' k (by omega)
    refine ⟨c, ?_⟩
    calc milnorAct G.toMonoid n x c
        = dlToMilnor G.toMonoid n (milnorToDL G n (milnorAct G.toMonoid n x c)) :=
          (p3_right G n _).symm
      _ = dlToMilnor G.toMonoid n (dlAct G.toMonoid n (milnorToDL G n x) c) := by
          rw [p3_act]
      _ = dlToMilnor G.toMonoid n (milnorToDL G n y) := by rw [key]
      _ = y := p3_right G n y

theorem pillar3 : Pillar3GroupInverseAndBaseOrbitIdentification := by
  unfold Pillar3GroupInverseAndBaseOrbitIdentification
  exact ⟨p3_left, p3_right, p3_act, p3_face, p3_orbit⟩

-- Pillar 4

noncomputable def groupOf (M : MonoidOps)
    (hg : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) :
    GroupOps where
  toMonoid := M
  inv := fun a => Classical.choose (hg a)
  mul_left_inv := fun a => (Classical.choose_spec (hg a)).1
  mul_right_inv := fun a => (Classical.choose_spec (hg a)).2

theorem bij_of_group (M : MonoidOps)
    (hg : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) (n : ℕ) :
    (∀ f g : Fin (n + 1) → M.Carrier, dlToMilnor M n f = dlToMilnor M n g → f = g) ∧
    (∀ y : Fin (n + 1) → M.Carrier, ∃ f : Fin (n + 1) → M.Carrier, dlToMilnor M n f = y) := by
  refine ⟨fun f g hfg => ?_,
    fun y => ⟨milnorToDL (groupOf M hg) n y, p3_right (groupOf M hg) n y⟩⟩
  have e1 := p3_left (groupOf M hg) n f
  have e2 := p3_left (groupOf M hg) n g
  have e3 := congrArg (milnorToDL (groupOf M hg) n) hfg
  exact e1.symm.trans (e3.trans e2)

theorem left_to_group (M : MonoidOps) (hl : ∀ a : M.Carrier, ∃ b, M.mul b a = M.one) :
    ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one := by
  intro a
  obtain ⟨b, hb⟩ := hl a
  obtain ⟨c, hc⟩ := hl b
  refine ⟨b, hb, ?_⟩
  have hca : c = a := by
    calc c = M.mul c M.one := (M.mul_one c).symm
      _ = M.mul c (M.mul b a) := by rw [hb]
      _ = M.mul (M.mul c b) a := (M.mul_assoc c b a).symm
      _ = a := by rw [hc, M.one_mul]
  rw [← hca]
  exact hc

theorem surj_to_group (M : MonoidOps)
    (hs : ∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) :
    ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one := by
  apply left_to_group
  intro a
  obtain ⟨f, hf⟩ := hs (fun k => if k.val = 0 then M.one else a)
  have h0 := congrFun hf ⟨0, by decide⟩
  have h1 := congrFun hf ⟨1, by decide⟩
  rw [phi1_0] at h0
  rw [phi1_1] at h1
  have h1' : f ⟨1, by decide⟩ = a := h1
  have h0' : M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) = M.one := h0
  rw [h1'] at h0'
  exact ⟨f ⟨0, by decide⟩, h0'⟩

theorem p4_char (M : MonoidOps) :
    ((∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) ↔
     (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one)) ∧
    ((∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) ↔
     (∀ (n : Nat),
       (∀ f g : Fin (n + 1) → M.Carrier, dlToMilnor M n f = dlToMilnor M n g → f = g) ∧
       (∀ y : Fin (n + 1) → M.Carrier, ∃ f : Fin (n + 1) → M.Carrier, dlToMilnor M n f = y))) :=
  ⟨⟨surj_to_group M, fun hg => (bij_of_group M hg 1).2⟩,
    ⟨bij_of_group M, fun h => surj_to_group M (h 1).2⟩⟩

theorem p4_natAdd :
    (∀ f g : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f = dlToMilnor natAddMonoid 1 g → f = g) ∧
    (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f ≠ y) := by
  constructor
  · intro f g hfg
    have h0 := congrFun hfg ⟨0, by decide⟩
    have h1 := congrFun hfg ⟨1, by decide⟩
    rw [phi1_0 natAddMonoid f, phi1_0 natAddMonoid g] at h0
    rw [phi1_1 natAddMonoid f, phi1_1 natAddMonoid g] at h1
    have h0' : f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := h0
    have h1' : f ⟨1, by decide⟩ = g ⟨1, by decide⟩ := h1
    funext k
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => omega
    | 1, _ => exact h1'
    | k + 2, hk => omega
  · refine ⟨fun k => if k.val = 0 then 0 else 1, fun f hf => ?_⟩
    have h0 := congrFun hf ⟨0, by decide⟩
    have h1 := congrFun hf ⟨1, by decide⟩
    rw [phi1_0 natAddMonoid f] at h0
    rw [phi1_1 natAddMonoid f] at h1
    have h0' : f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = 0 := h0
    have h1' : f ⟨1, by decide⟩ = 1 := h1
    omega

theorem p4_natMul :
    (∃ f g : Fin 2 → Nat, f ≠ g ∧ dlToMilnor natMulMonoid 1 f = dlToMilnor natMulMonoid 1 g) ∧
    (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natMulMonoid 1 f ≠ y) := by
  constructor
  · refine ⟨fun _ => 0, fun k => if k.val = 0 then 1 else 0, fun h => ?_, ?_⟩
    · have h0 := congrFun h ⟨0, by decide⟩
      have h0' : (0 : ℕ) = 1 := h0
      exact absurd h0' (by decide)
    · funext k
      obtain ⟨k, hk⟩ := k
      match k, hk with
      | 0, _ =>
        first
          | rfl
          | decide
          | ((rw [phi1_0 natMulMonoid, phi1_0 natMulMonoid]) <;> rfl)
      | 1, _ =>
        first
          | rfl
          | decide
          | ((rw [phi1_1 natMulMonoid, phi1_1 natMulMonoid]) <;> rfl)
      | k + 2, hk => omega
  · refine ⟨fun k => if k.val = 0 then 1 else 0, fun f hf => ?_⟩
    have h0 := congrFun hf ⟨0, by decide⟩
    have h1 := congrFun hf ⟨1, by decide⟩
    rw [phi1_0 natMulMonoid f] at h0
    rw [phi1_1 natMulMonoid f] at h1
    have h0' : f ⟨0, by decide⟩ * f ⟨1, by decide⟩ = 1 := h0
    have h1' : f ⟨1, by decide⟩ = 0 := h1
    rw [h1', Nat.mul_zero] at h0'
    exact absurd h0' (by decide)

theorem pillar4 : Pillar4MonoidVsGroupDichotomy := by
  unfold Pillar4MonoidVsGroupDichotomy
  exact ⟨p4_char, p4_natAdd, p4_natMul⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_450443.main :=
  ⟨Sol.pillar1, Sol.pillar2, Sol.pillar3, Sol.pillar4⟩
