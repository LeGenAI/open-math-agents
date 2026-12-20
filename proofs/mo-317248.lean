import OMAStatements.S_mo_317248

namespace Sol

open OMA.S_mo_317248

theorem part1 {A B C L M N : Type} (u : A → C) (v : B → C)
    (s : L → N) (t : M → N) (a : A → L) (b : B → M) (c : C → N)
    (hu : ∀ x, s (a x) = c (u x)) (hv : ∀ y, t (b y) = c (v y))
    (ha : Bij a) (hb : Bij b) (hc : ∀ x y, c x = c y → x = y) :
    Bij (restrict u v s t a b c hu hv) := by
  intro q
  obtain ⟨⟨l, m⟩, hq⟩ := q
  obtain ⟨x, hx, hxu⟩ := ha l
  obtain ⟨y, hy, hyu⟩ := hb m
  have hlm : s l = t m := hq
  have huv : u x = v y := by
    apply hc
    rw [← hu x, ← hv y, hx, hy]
    exact hlm
  refine ⟨⟨(x, y), huv⟩, ?_, ?_⟩
  · apply Subtype.ext
    show (a x, b y) = (l, m)
    rw [hx, hy]
  · intro p' hp'
    have h1 : a p'.val.1 = l := congrArg (fun r : D s t => r.val.1) hp'
    have h2 : b p'.val.2 = m := congrArg (fun r : D s t => r.val.2) hp'
    apply Subtype.ext
    exact Prod.ext (hxu _ h1) (hyu _ h2)

theorem part2a {A B C : Type} (u : A → C) (v : B → C) (hv : Bij v) :
    Bij (fun p : D u v => p.val.1) := by
  intro x
  obtain ⟨y, hy, hyu⟩ := hv (u x)
  refine ⟨⟨(x, y), hy.symm⟩, rfl, ?_⟩
  intro p' hp'
  have hp1 : p'.val.1 = x := hp'
  have hprop : u p'.val.1 = v p'.val.2 := p'.property
  apply Subtype.ext
  refine Prod.ext hp1 ?_
  show p'.val.2 = y
  apply hyu
  rw [← hprop, hp1]

theorem part2b {A B C : Type} (u : A → C) (v : B → C) (hu : Bij u) :
    Bij (fun p : D u v => p.val.2) := by
  intro y
  obtain ⟨x, hx, hxu⟩ := hu (v y)
  refine ⟨⟨(x, y), hx⟩, rfl, ?_⟩
  intro p' hp'
  have hp2 : p'.val.2 = y := hp'
  have hprop : u p'.val.1 = v p'.val.2 := p'.property
  apply Subtype.ext
  refine Prod.ext ?_ hp2
  show p'.val.1 = x
  apply hxu
  rw [hprop, hp2]

theorem part3 {G I : Type} (mul : G → G → G) (e : G) (hr : ∀ x, mul x e = x)
    (hl : ∀ x, mul e x = x) (ρ σ : I → G) :
    (∃ f : G → G, f e = e ∧ (∀ x y, f (mul x y) = mul (f x) y) ∧
        (∀ i x, f (mul (ρ i) x) = mul (σ i) (f x))) ↔ ρ = σ := by
  constructor
  · rintro ⟨f, hfe, hfm, hfr⟩
    have hid : ∀ y, f y = y := by
      intro y
      have h := hfm e y
      rw [hl, hfe, hl] at h
      exact h
    funext i
    have h := hfr i e
    rw [hr, hid, hid, hr] at h
    exact h
  · rintro rfl
    exact ⟨id, rfl, fun x y => rfl, fun i x => rfl⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_317248.main :=
  ⟨fun u v s t a b c hu hv ha hb hc => Sol.part1 u v s t a b c hu hv ha hb hc,
   fun u v => ⟨Sol.part2a u v, Sol.part2b u v⟩,
   fun mul e hr hl ρ σ => Sol.part3 mul e hr hl ρ σ⟩
