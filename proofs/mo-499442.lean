import OMAStatements.S_mo_499442
import Mathlib

namespace Sol

open MeasureTheory Computability
open OMA.S_mo_499442
open scoped ENNReal


section Toolkit

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
variable {O : Set (ℕ →. ℕ)}

theorem nri_some : Nat.RecursiveIn O Part.some := Nat.Partrec.some.recursiveIn

theorem ri_comp {f : β →. σ} {g : α → β} (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O fun a => f (g a) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by
    simp only [Part.map_some, Part.bind_eq_bind]
    rcases e : Encodable.decode (α := α) n with - | a <;> simp [Encodable.encodek]

theorem ci_comp {f : β → σ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => f (g a) :=
  ri_comp (f := fun b => Part.some (f b)) hf hg

theorem ci_pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => (f a, g a) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by
    cases Encodable.decode (α := α) n <;> simp [Seq.seq]

theorem ci_of_eq {f g : α → σ} (hf : ComputableIn O f) (H : ∀ a, f a = g a) :
    ComputableIn O g :=
  (funext H : f = g) ▸ hf

theorem ci_oracle {g : ℕ → ℕ} (h : (fun n => Part.some (g n)) ∈ O) : ComputableIn O g :=
  RecursiveIn.oracle _ h

theorem nri_prec' {f g h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hg : Nat.RecursiveIn O g)
    (hh : Nat.RecursiveIn O h) :
    Nat.RecursiveIn O fun a => (f a).bind fun n => n.rec (g a)
      fun y IH => do {let i ← IH; h (Nat.pair a (Nat.pair y i))} :=
  ((Nat.RecursiveIn.prec hg hh).comp (Nat.RecursiveIn.pair nri_some hf)).of_eq fun a =>
    Part.ext fun s => by simp [Seq.seq]

theorem ri_nat_rec {f : α → ℕ} {g : α →. σ} {h : α → ℕ × σ →. σ} (hf : ComputableIn O f)
    (hg : RecursiveIn O g) (hh : RecursiveIn O fun p : α × (ℕ × σ) => h p.1 p.2) :
    RecursiveIn O fun a => (f a).rec (g a) fun y IH => IH.bind fun i => h a (y, i) :=
  (nri_prec' hf hg hh).of_eq fun n => by
    rcases e : Encodable.decode (α := α) n with - | a
    · simp
    · simp only [Part.coe_some, Part.bind_some]
      induction f a <;> simp_all

theorem ci_nat_rec {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ} (hf : ComputableIn O f)
    (hg : ComputableIn O g) (hh : ComputableIn O fun p : α × (ℕ × σ) => h p.1 p.2) :
    ComputableIn O fun a =>
      Nat.rec (motive := fun _ => σ) (g a) (fun y IH => h a (y, IH)) (f a) :=
  (ri_nat_rec (g := fun a => Part.some (g a)) (h := fun a p => Part.some (h a p))
      hf hg hh).of_eq fun a => by
    (try simp)
    induction f a <;> simp [*]

theorem rfind_some_eq {P : ℕ → Bool} (H : ∃ n, P n = true) :
    Nat.rfind ((fun k => Part.some (P k)) : ℕ →. Bool) = Part.some (Nat.find H) := by
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec H).symm,
    fun {m} hm => Part.mem_some_iff.2 ?_⟩)
  have := Nat.find_min H hm
  revert this
  cases P m <;> simp

theorem ci_find {p : α → ℕ → Bool} (hp : ComputableIn O fun z : α × ℕ => p z.1 z.2)
    (H : ∀ a, ∃ n, p a n = true) : ComputableIn O fun a => Nat.find (H a) := by
  have hc : ComputableIn O fun z : α × ℕ => (if p z.1 z.2 then 0 else 1 : ℕ) :=
    ci_comp (f := fun b : Bool => if b then 0 else 1) (Primrec.dom_bool _).computableIn hp
  refine (Nat.RecursiveIn.rfind hc).of_eq fun n => ?_
  rcases e : Encodable.decode (α := α) n with - | a
  · simp only [Part.coe_none, Part.bind_none]
    apply Nat.rfind_zero_none
    simp [e]
  · simp only [Part.coe_some, Part.bind_some, Part.map_some, Encodable.encode_nat]
    rw [← rfind_some_eq (H a)]
    congr 1
    funext m
    cases hpm : p a m <;> simp [e, hpm]

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end Toolkit


def gcyl {β : Type*} (w : List β) : Set (ℕ → β) := {x | ∀ i : Fin w.length, x i.1 = w[i.1]}

theorem mem_gcyl {β : Type*} {w : List β} {y : ℕ → β} :
    y ∈ gcyl w ↔ ∀ i (h : i < w.length), y i = w[i] := by
  simp only [gcyl, Set.mem_setOf_eq]
  exact ⟨fun H i h => H ⟨i, h⟩, fun H i => H i.1 i.2⟩

theorem mem_gcyl_snoc {β : Type*} {w : List β} {c : β} {y : ℕ → β} :
    y ∈ gcyl (w ++ [c]) ↔ y ∈ gcyl w ∧ y w.length = c := by
  simp only [mem_gcyl, List.length_append, List.length_singleton]
  constructor
  · intro H
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [H i (by omega), List.getElem_append_left hi]
    · rw [H w.length (by omega)]
      simp
  · rintro ⟨H1, H2⟩ i hi
    rcases Nat.lt_or_ge i w.length with h | h
    · rw [H1 i h, List.getElem_append_left h]
    · obtain rfl : i = w.length := by omega
      rw [H2]
      simp

theorem measurableSet_gcyl {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (w : List β) : MeasurableSet (gcyl w) := by
  have : gcyl w = ⋂ i : Fin w.length, (fun y : ℕ → β => y i.1) ⁻¹' {w[i.1]} := by
    ext y
    simp only [gcyl, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) (measurableSet_singleton _)

theorem measurableSet_cantorCyl (w : List Bool) : MeasurableSet (cantorCyl w) :=
  measurableSet_gcyl w

def optSet {β γ : Type*} (A : List β → Set γ) : Option (List β) → Set γ
  | some w => A w
  | none => ∅

theorem mem_optSet {β γ : Type*} {A : List β → Set γ} {o : Option (List β)} {y : γ} :
    y ∈ optSet A o ↔ ∃ w, o = some w ∧ y ∈ A w := by
  cases o <;> simp [optSet]

theorem enumOpen_eq {γ β : Type*} (cyl : List β → Set γ) (e : ℕ × ℕ → Option (List β))
    (n : ℕ) : enumOpen cyl e n = ⋃ k, optSet cyl (e (n, k)) := by
  unfold enumOpen
  exact Set.iUnion_congr fun k => by cases e (n, k) <;> rfl


theorem atom_random {γ β : Type*} [MeasurableSpace γ] [Primcodable β] (cyl : List β → Set γ)
    (O : Set (ℕ →. ℕ)) (μ : Measure γ) (x : γ) (hx : 0 < μ {x}) : IsMLRandom cyl O μ x := by
  rintro U ⟨e, -, -, hU⟩ hxU
  rw [Set.mem_iInter] at hxU
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hx.ne'
  have h1 : μ {x} ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    (measure_mono (Set.singleton_subset_iff.2 (hxU n))).trans (hU n)
  exact absurd (h1.trans_lt hn) (lt_irrefl _)


def pfx {β : Type*} (x : ℕ → β) (N : ℕ) : List β := (List.range N).map x

theorem pfx_succ {β : Type*} (x : ℕ → β) (N : ℕ) : pfx x (N + 1) = pfx x N ++ [x N] := by
  show (List.range (Nat.succ N)).map x = (List.range N).map x ++ [x N]
  rw [List.range_succ]
  simp

theorem mem_gcyl_pfx {β : Type*} {x y : ℕ → β} {N : ℕ} :
    y ∈ gcyl (pfx x N) ↔ ∀ i < N, y i = x i := by
  rw [mem_gcyl]
  simp only [pfx, List.length_map, List.length_range, List.getElem_map, List.getElem_range]

theorem antitone_pfx {β : Type*} (x : ℕ → β) : Antitone fun N => gcyl (pfx x N) :=
  fun N M hNM y hy => mem_gcyl_pfx.2 fun i hi => mem_gcyl_pfx.1 hy i (lt_of_lt_of_le hi hNM)

theorem iInter_pfx {β : Type*} (x : ℕ → β) : ⋂ N, gcyl (pfx x N) = {x} := by
  ext y
  simp only [Set.mem_iInter, mem_gcyl_pfx, Set.mem_singleton_iff]
  constructor
  · intro H
    funext i
    exact H (i + 1) i (Nat.lt_succ_self i)
  · rintro rfl N i _
    rfl

theorem gcyl_split_bool (w : List Bool) :
    gcyl w = gcyl (w ++ [true]) ∪ gcyl (w ++ [false]) := by
  ext y
  rw [Set.mem_union, mem_gcyl_snoc, mem_gcyl_snoc]
  cases y w.length <;> simp

theorem disjoint_tf (w : List Bool) : Disjoint (gcyl (w ++ [true])) (gcyl (w ++ [false])) :=
  Set.disjoint_left.2 fun y h1 h2 => by
    rw [mem_gcyl_snoc] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.2 (by decide)

theorem measure_split_bool (μ : Measure (ℕ → Bool)) (w : List Bool) :
    μ (gcyl w) = μ (gcyl (w ++ [true])) + μ (gcyl (w ++ [false])) := by
  rw [← measure_union (disjoint_tf w) (measurableSet_gcyl _), ← gcyl_split_bool]

theorem dec_step (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] (q : List Bool × ℕ → ℕ)
    (hq : ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k)
    (c : ℝ) (k : ℕ) (hk : (2⁻¹ : ℝ) ^ k < c / 4) (w : List Bool) (a : Bool)
    (hw : (μ (gcyl w)).toReal < 3 * c / 2) (hgood : c ≤ (μ (gcyl (w ++ [a]))).toReal) :
    decide (q (w ++ [false], k) < q (w ++ [true], k)) = a := by
  have hsum : (μ (gcyl w)).toReal =
      (μ (gcyl (w ++ [true]))).toReal + (μ (gcyl (w ++ [false]))).toReal := by
    rw [measure_split_bool μ w, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have key : ∀ g b : List Bool, c ≤ (μ (gcyl g)).toReal → (μ (gcyl b)).toReal < c / 2 →
      q (b, k) < q (g, k) := by
    intro g b hg hb
    have h1 := hq g k
    have h3 := hq b k
    rw [abs_le] at h1 h3
    have : (q (b, k) : ℝ) / 2 ^ k < (q (g, k) : ℝ) / 2 ^ k := by
      linarith [h1.1, h3.2]
    exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 this
  cases a
  · have hb : (μ (gcyl (w ++ [true]))).toReal < c / 2 := by linarith
    rw [decide_eq_false_iff_not]
    exact not_lt.2 (key _ _ hgood hb).le
  · have hb : (μ (gcyl (w ++ [false]))).toReal < c / 2 := by linarith
    exact decide_eq_true (key _ _ hgood hb)

def atomSeq (q : List Bool × ℕ → ℕ) (k : ℕ) (L0 : List Bool) (n : ℕ) : List Bool :=
  Nat.rec (motive := fun _ => List Bool) L0
    (fun _ L => L ++ [decide (q (L ++ [false], k) < q (L ++ [true], k))]) n

theorem atomSeq_succ (q : List Bool × ℕ → ℕ) (k : ℕ) (L0 : List Bool) (n : ℕ) :
    atomSeq q k L0 (n + 1) = atomSeq q k L0 n ++
      [decide (q (atomSeq q k L0 n ++ [false], k) < q (atomSeq q k L0 n ++ [true], k))] :=
  rfl

theorem part3 (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool)
    (hμ : IsComputableMeasure cantorCyl ∅ μ) (hx : 0 < μ {x}) : Computable x := by
  obtain ⟨q, hqc, hq⟩ := hμ
  have hqcomp : Computable q := recursiveIn_empty_iff.1 hqc
  have hq' : ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k := hq
  have hc : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  have hlow : ∀ N, (μ {x}).toReal ≤ (μ (gcyl (pfx x N))).toReal := fun N =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.2 (mem_gcyl_pfx.2 fun _ _ => rfl)))
  have hT : Filter.Tendsto (fun N => (μ (gcyl (pfx x N))).toReal) Filter.atTop
      (nhds (μ {x}).toReal) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun N => gcyl (pfx x N))
      (fun N => (measurableSet_gcyl _).nullMeasurableSet) (antitone_pfx x)
      ⟨0, measure_ne_top _ _⟩
    rw [iInter_pfx x] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hT.eventually (eventually_lt_nhds
    (show (μ {x}).toReal < 3 * (μ {x}).toReal / 2 by linarith)))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (μ {x}).toReal / 4 by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  have hdec : ∀ N, N0 ≤ N →
      decide (q (pfx x N ++ [false], k) < q (pfx x N ++ [true], k)) = x N := by
    intro N hN
    refine dec_step μ q hq' _ k hk (pfx x N) (x N) (hN0 N hN) ?_
    rw [← pfx_succ]
    exact hlow (N + 1)
  have hseq : ∀ n, atomSeq q k (pfx x N0) n = pfx x (N0 + n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [atomSeq_succ, ih, hdec _ (Nat.le_add_right _ _),
        show N0 + (n + 1) = N0 + n + 1 by omega, pfx_succ]
  have hh : Computable fun p : ℕ × (ℕ × List Bool) =>
      p.2.2 ++ [decide (q (p.2.2 ++ [false], k) < q (p.2.2 ++ [true], k))] := by
    have hL : Primrec fun p : ℕ × (ℕ × List Bool) => p.2.2 := Primrec.snd.comp Primrec.snd
    have hA : Computable fun p : ℕ × (ℕ × List Bool) => q (p.2.2 ++ [false], k) :=
      hqcomp.comp (Primrec.pair (Primrec.list_concat.comp hL (Primrec.const false))
        (Primrec.const k)).to_comp
    have hB : Computable fun p : ℕ × (ℕ × List Bool) => q (p.2.2 ++ [true], k) :=
      hqcomp.comp (Primrec.pair (Primrec.list_concat.comp hL (Primrec.const true))
        (Primrec.const k)).to_comp
    exact Primrec.list_concat.to_comp.comp hL.to_comp (Primrec.nat_lt.decide.to_comp.comp hA hB)
  have hrec : Computable fun n => atomSeq q k (pfx x N0) (n + 1) :=
    Computable.nat_rec (f := fun n : ℕ => n + 1) (g := fun _ => pfx x N0)
      (h := fun _ s => s.2 ++ [decide (q (s.2 ++ [false], k) < q (s.2 ++ [true], k))])
      Computable.succ (Computable.const _) hh
  refine ((Primrec.list_getD false).to_comp.comp hrec Computable.id).of_eq fun n => ?_
  show (atomSeq q k (pfx x N0) (n + 1)).getD n false = x n
  rw [hseq, pfx, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show n < N0 + (n + 1) by omega)]
  try rfl


def recAll (t : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && t i) n

theorem recAll_iff (t : ℕ → Bool) (n : ℕ) : recAll t n = true ↔ ∀ i < n, t i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro _
      rfl
  | succ n ih =>
    show (recAll t n && t n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact h1 i h
      · obtain rfl : i = n := by omega
        exact h2
    · intro H
      exact ⟨fun i hi => H i (by omega), H n (by omega)⟩

def dirChk {β : Type*} [Inhabited β] (ε : β → ℕ) (x : ℕ → β) (w : List β) : Bool :=
  recAll (fun i => decide (ε (x i) = ε (w.getD i default))) w.length

def dirQ {β : Type*} (chk : List β → Bool) (p : List β × ℕ) : ℕ :=
  if chk p.1 then 2 ^ p.2 else 0

theorem dirChk_iff {β : Type*} [Inhabited β] {ε : β → ℕ} (hinj : Function.Injective ε)
    (x : ℕ → β) (w : List β) : dirChk ε x w = true ↔ x ∈ gcyl w := by
  rw [dirChk, recAll_iff, mem_gcyl]
  constructor
  · intro H i hi
    have := hinj (of_decide_eq_true (H i hi))
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · intro H i hi
    apply decide_eq_true
    rw [H i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem dirChk_ci {β : Type*} [Primcodable β] [Inhabited β] {O : Set (ℕ →. ℕ)} {ε : β → ℕ}
    (hε : Primrec ε) {x : ℕ → β} (hv : ComputableIn O fun n => ε (x n)) :
    ComputableIn O (dirChk ε x) := by
  have hstep : ComputableIn O fun z : List β × (ℕ × Bool) =>
      (z.2.2 && decide (ε (x z.2.1) = ε (z.1.getD z.2.1 default))) := by
    have hΨ : Primrec fun u : ℕ × (List β × (ℕ × Bool)) =>
        (u.2.2.2 && decide (u.1 = ε (u.2.1.getD u.2.2.1 default))) :=
      Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.eq.decide.comp Primrec.fst (hε.comp ((Primrec.list_getD default).comp
          (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
    have hA : ComputableIn O fun z : List β × (ℕ × Bool) => ε (x z.2.1) :=
      ci_comp (f := fun n => ε (x n)) hv (Primrec.fst.comp Primrec.snd).computableIn
    exact ci_comp hΨ.computableIn (ci_pair hA ComputableIn.id)
  have := ci_nat_rec (f := fun w : List β => w.length) (g := fun _ => true)
    (h := fun w p => p.2 && decide (ε (x p.1) = ε (w.getD p.1 default)))
    Primrec.list_length.computableIn (ComputableIn.const true) hstep
  exact ci_of_eq this fun w => rfl

theorem dirac_cm {β : Type*} [Primcodable β] [Inhabited β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {O : Set (ℕ →. ℕ)} (x : ℕ → β) (ε : β → ℕ) (hε : Primrec ε)
    (hinj : Function.Injective ε) (hv : ComputableIn O fun n => ε (x n)) :
    ∃ q : List β × ℕ → ℕ, ComputableIn O q ∧
      ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - ((Measure.dirac x) (gcyl w)).toReal| ≤
        (2⁻¹ : ℝ) ^ k := by
  refine ⟨dirQ (dirChk ε x), ?_, fun w k => ?_⟩
  · have hP : Primrec fun z : Bool × ℕ => if z.1 = true then 2 ^ z.2 else 0 :=
      Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
        (primrec_pow.comp (Primrec.const 2) Primrec.snd) (Primrec.const 0)
    exact ci_of_eq (ci_comp hP.computableIn
      (ci_pair (ci_comp (dirChk_ci hε hv) ComputableIn.fst) ComputableIn.snd)) fun p => rfl
  · have hk : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
    by_cases hx : x ∈ gcyl w
    · have h1 : dirChk ε x w = true := (dirChk_iff hinj x w).2 hx
      have e1 : dirQ (dirChk ε x) (w, k) = 2 ^ k := by simp [dirQ, h1]
      rw [e1, Measure.dirac_apply_of_mem hx]
      have e2 : ((2 ^ k : ℕ) : ℝ) / 2 ^ k = 1 := by
        push_cast
        exact div_self (by positivity)
      rw [e2]
      simp only [ENNReal.toReal_one, sub_self, abs_zero]
      exact hk
    · have h1 : ¬ dirChk ε x w = true := fun h => hx ((dirChk_iff hinj x w).1 h)
      have e1 : dirQ (dirChk ε x) (w, k) = 0 := by simp [dirQ, h1]
      rw [e1, Measure.dirac_apply' x (measurableSet_gcyl w), Set.indicator_of_notMem hx]
      simp only [Nat.cast_zero, zero_div, ENNReal.toReal_zero, sub_self, abs_zero]
      exact hk

theorem part4 (x : ℕ → Bool) (O : Set (ℕ →. ℕ)) :
    IsMLRandom cantorCyl O (Measure.dirac x) x ∧
      IsComputableMeasure cantorCyl {cantorOracle x} (Measure.dirac x) := by
  refine ⟨atom_random _ O _ x ?_, ?_⟩
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact one_pos
  · have hinj : Function.Injective (fun b : Bool => if b then 1 else 0) := by
      intro a b h
      cases a <;> cases b <;> simp_all
    exact dirac_cm (O := {cantorOracle x}) x _ (Primrec.dom_bool _) hinj
      (ci_oracle (Set.mem_singleton _))

theorem part5 (x : ℕ → ℕ) (O : Set (ℕ →. ℕ)) :
    IsMLRandom baireCyl O (Measure.dirac x) x ∧
      IsComputableMeasure baireCyl {baireOracle x} (Measure.dirac x) := by
  refine ⟨atom_random _ O _ x ?_, ?_⟩
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact one_pos
  · exact dirac_cm (O := {baireOracle x}) x id Primrec.id Function.injective_id
      (ci_oracle (Set.mem_singleton _))


theorem part6 (μ : Measure (ℕ → Bool)) (h : NullSingletonClass μ) (x : ℕ → Bool) :
    μ {x} = 0 :=
  h.measure_singleton x


def pushE (e : ℕ × ℕ → Option (List Bool)) (pull : List Bool × ℕ → Option (List ℕ))
    (p : ℕ × ℕ) : Option (List ℕ) :=
  (e (p.1, p.2.unpair.1)).bind fun w => pull (w, p.2.unpair.2)

theorem pushE_ci {O : Set (ℕ →. ℕ)} {e : ℕ × ℕ → Option (List Bool)}
    {pull : List Bool × ℕ → Option (List ℕ)} (hec : ComputableIn O e)
    (hpc : ComputableIn O pull) : ComputableIn O (pushE e pull) := by
  have hA : ComputableIn O fun p : ℕ × ℕ => e (p.1, p.2.unpair.1) :=
    ci_comp hec (Primrec.pair Primrec.fst
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).computableIn
  have hG : Primrec fun o : Option (List Bool) => o.getD [] :=
    Primrec.option_getD.comp Primrec.id (Primrec.const [])
  have hB : ComputableIn O fun p : ℕ × ℕ =>
      pull ((e (p.1, p.2.unpair.1)).getD [], p.2.unpair.2) :=
    ci_comp hpc (ci_pair (ci_comp hG.computableIn hA)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn)
  have hΨ : Primrec fun z : Option (List Bool) × Option (List ℕ) => z.1.bind fun _ => z.2 :=
    Primrec.option_bind Primrec.fst (Primrec.snd.comp Primrec.fst).to₂
  refine ci_of_eq (ci_comp hΨ.computableIn (ci_pair hA hB)) fun p => ?_
  simp only [pushE]
  cases e (p.1, p.2.unpair.1) <;> rfl

theorem push_pre {F : (ℕ → ℕ) → (ℕ → Bool)} {e : ℕ × ℕ → Option (List Bool)}
    {pull : List Bool × ℕ → Option (List ℕ)}
    (hpull : ∀ w, F ⁻¹' cantorCyl w = ⋃ k, optSet baireCyl (pull (w, k))) (n : ℕ) :
    F ⁻¹' enumOpen cantorCyl e n = enumOpen baireCyl (pushE e pull) n := by
  ext y
  simp only [enumOpen_eq, Set.mem_preimage, Set.mem_iUnion, mem_optSet]
  constructor
  · rintro ⟨k, w, hw, hy⟩
    have hy' : y ∈ F ⁻¹' cantorCyl w := hy
    rw [hpull w, Set.mem_iUnion] at hy'
    obtain ⟨j, hj⟩ := hy'
    obtain ⟨u, hu, hyu⟩ := mem_optSet.1 hj
    exact ⟨Nat.pair k j, u, by simp [pushE, hw, hu], hyu⟩
  · rintro ⟨m, u, hu, hyu⟩
    simp only [pushE] at hu
    obtain ⟨w, hw, hwu⟩ := Option.bind_eq_some_iff.1 hu
    refine ⟨m.unpair.1, w, hw, ?_⟩
    have : y ∈ F ⁻¹' cantorCyl w := by
      rw [hpull w, Set.mem_iUnion]
      exact ⟨m.unpair.2, mem_optSet.2 ⟨u, hwu, hyu⟩⟩
    exact this

theorem push_random (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ))
    (hF : Measurable F) (pull : List Bool × ℕ → Option (List ℕ)) (hpc : ComputableIn O pull)
    (hpull : ∀ w, F ⁻¹' cantorCyl w = ⋃ k, optSet baireCyl (pull (w, k)))
    (x : ℕ → ℕ) (hx : IsMLRandom baireCyl O μ x) :
    IsMLRandom cantorCyl O (Measure.map F μ) (F x) := by
  rintro U ⟨e, hec, hU, hUm⟩ hxU
  refine hx (fun n => F ⁻¹' U n) ⟨pushE e pull, pushE_ci hec hpc, fun n => ?_, fun n => ?_⟩ ?_
  · show F ⁻¹' U n = _
    rw [hU n]
    exact push_pre hpull n
  · exact (Measure.le_map_apply hF.aemeasurable (U n)).trans (hUm n)
  · exact Set.mem_iInter.2 fun n => Set.mem_iInter.1 hxU n


theorem aux_zero (x : ℕ → ℕ) (k r : ℕ) : baireToCantorAux x k r 0 = decide (r ≠ 0) := by
  cases r <;> simp [baireToCantorAux]

theorem aux_succ (x : ℕ → ℕ) (k r p : ℕ) : baireToCantorAux x k r (p + 1) =
    if r = 0 then baireToCantorAux x (k + 1) (x (k + 1)) p
    else baireToCantorAux x k (r - 1) p := by
  cases r <;> simp [baireToCantorAux]

theorem aux_lt (x : ℕ → ℕ) (k : ℕ) : ∀ j r, j < r → baireToCantorAux x k r j = true := by
  intro j
  induction j with
  | zero =>
    intro r hr
    rw [aux_zero]
    exact decide_eq_true (by omega)
  | succ j ih =>
    intro r hr
    rw [aux_succ, if_neg (show r ≠ 0 by omega)]
    exact ih _ (by omega)

theorem aux_self (x : ℕ → ℕ) (k : ℕ) : ∀ r, baireToCantorAux x k r r = false := by
  intro r
  induction r with
  | zero =>
    rw [aux_zero]
    simp
  | succ r ih =>
    rw [aux_succ, if_neg (show r + 1 ≠ 0 by omega), Nat.add_sub_cancel]
    exact ih

theorem aux_skip (x : ℕ → ℕ) (k j : ℕ) :
    ∀ r, baireToCantorAux x k r (r + 1 + j) = baireToCantorAux x (k + 1) (x (k + 1)) j := by
  intro r
  induction r with
  | zero => rw [show 0 + 1 + j = j + 1 by omega, aux_succ, if_pos rfl]
  | succ r ih =>
    rw [show r + 1 + 1 + j = (r + 1 + j) + 1 by omega, aux_succ,
      if_neg (show r + 1 ≠ 0 by omega), Nat.add_sub_cancel, ih]

def bstart (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bstart x k + x k + 1

theorem bstart_zero (x : ℕ → ℕ) : bstart x 0 = 0 := rfl

theorem bstart_succ (x : ℕ → ℕ) (k : ℕ) : bstart x (k + 1) = bstart x k + x k + 1 := rfl

theorem b_block (x : ℕ → ℕ) :
    ∀ k j, baireToCantor x (bstart x k + j) = baireToCantorAux x k (x k) j := by
  intro k
  induction k with
  | zero =>
    intro j
    show baireToCantorAux x 0 (x 0) (bstart x 0 + j) = _
    rw [bstart_zero, Nat.zero_add]
  | succ k ih =>
    intro j
    rw [bstart_succ, show bstart x k + x k + 1 + j = bstart x k + (x k + 1 + j) by omega, ih,
      aux_skip]

theorem b_block_true (x : ℕ → ℕ) (k j : ℕ) (h : j < x k) :
    baireToCantor x (bstart x k + j) = true := by
  rw [b_block]
  exact aux_lt x k j (x k) h

theorem b_block_false (x : ℕ → ℕ) (k : ℕ) : baireToCantor x (bstart x k + x k) = false := by
  rw [b_block]
  exact aux_self x k (x k)

theorem bstart_ge (x : ℕ → ℕ) : ∀ k, k ≤ bstart x k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [bstart_succ]
    omega

theorem bstart_congr {x y : ℕ → ℕ} : ∀ k, (∀ i < k, x i = y i) → bstart x k = bstart y k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [bstart_succ, bstart_succ, ih (fun i hi => h i (by omega)), h k (by omega)]


theorem part8 : Function.Injective baireToCantor := by
  intro x y hxy
  have key : ∀ k, bstart x k = bstart y k → x k = y k := by
    intro k hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := b_block_false x k
      have h2 := b_block_true y k (x k) h
      rw [← hk, ← hxy, h1] at h2
      exact Bool.false_ne_true h2
    · have h1 := b_block_false y k
      have h2 := b_block_true x k (y k) h
      rw [hk, hxy, h1] at h2
      exact Bool.false_ne_true h2
  have hb : ∀ k, bstart x k = bstart y k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [bstart_succ, bstart_succ, ih, key k ih]
  funext k
  exact key k (hb k)


theorem aux_meas : ∀ p k (R : (ℕ → ℕ) → ℕ), Measurable R →
    Measurable fun x => baireToCantorAux x k (R x) p := by
  intro p
  induction p with
  | zero =>
    intro k R hR
    have : (fun x => baireToCantorAux x k (R x) 0) = fun x => decide (R x ≠ 0) :=
      funext fun x => aux_zero x k (R x)
    rw [this]
    exact (measurable_from_nat (f := fun r => decide (r ≠ 0))).comp hR
  | succ p ih =>
    intro k R hR
    have : (fun x => baireToCantorAux x k (R x) (p + 1)) = fun x =>
        if R x = 0 then baireToCantorAux x (k + 1) (x (k + 1)) p
        else baireToCantorAux x k (R x - 1) p :=
      funext fun x => aux_succ x k (R x) p
    rw [this]
    exact Measurable.ite (hR (measurableSet_singleton 0))
      (ih (k + 1) (fun x => x (k + 1)) (measurable_pi_apply (k + 1)))
      (ih k (fun x => R x - 1) ((measurable_from_nat (f := fun r => r - 1)).comp hR))

theorem part9 : Measurable baireToCantor :=
  measurable_pi_lambda _ fun n => aux_meas n 0 (fun x => x 0) (measurable_pi_apply 0)


def bstep (x : ℕ → ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 = 0 then (s.1 + 1, x (s.1 + 1)) else (s.1, s.2 - 1)

def bstate (x : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0, x 0) (fun _ s => bstep x s) n

theorem aux_iter (x : ℕ → ℕ) :
    ∀ p k r, baireToCantorAux x k r p = decide (((bstep x)^[p] (k, r)).2 ≠ 0) := by
  intro p
  induction p with
  | zero =>
    intro k r
    rw [aux_zero]
    rfl
  | succ p ih =>
    intro k r
    rw [aux_succ, Function.iterate_succ_apply]
    by_cases hr : r = 0
    · rw [if_pos hr, ih]
      simp [bstep, hr]
    · rw [if_neg hr, ih]
      simp [bstep, hr]

theorem bstate_eq (x : ℕ → ℕ) : ∀ n, bstate x n = (bstep x)^[n] (0, x 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem B_state (x : ℕ → ℕ) (n : ℕ) : baireToCantor x n = decide ((bstate x n).2 ≠ 0) := by
  rw [bstate_eq]
  exact aux_iter x n 0 (x 0)

theorem bstep_ci {O : Set (ℕ →. ℕ)} {x : ℕ → ℕ} (hx : ComputableIn O x) :
    ComputableIn O (bstep x) := by
  have hΦ : Primrec fun z : ℕ × (ℕ × ℕ) =>
      if z.2.2 = 0 then (z.2.1 + 1, z.1) else (z.2.1, z.2.2 - 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
        Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
  have hv : ComputableIn O fun s : ℕ × ℕ => x (s.1 + 1) :=
    ci_comp hx (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).computableIn
  exact ci_of_eq (ci_comp hΦ.computableIn (ci_pair hv ComputableIn.id)) fun s => rfl

theorem bstate_ci {O : Set (ℕ →. ℕ)} {x : ℕ → ℕ} (hx : ComputableIn O x) :
    ComputableIn O (bstate x) :=
  ci_of_eq (ci_nat_rec (f := id) (g := fun _ => (0, x 0)) (h := fun _ p => bstep x p.2)
    ComputableIn.id (ComputableIn.const _)
    (ci_comp (bstep_ci hx) (Primrec.snd.comp Primrec.snd).computableIn)) fun n => rfl

theorem part10a (x : ℕ → ℕ) :
    TuringReducible (cantorOracle (baireToCantor x)) (baireOracle x) := by
  have hx : ComputableIn {baireOracle x} x := ci_oracle (Set.mem_singleton _)
  have hc : Primrec fun s : ℕ × ℕ => if s.2 = 0 then 0 else 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.const 1)
  have h := ci_comp hc.computableIn (bstate_ci hx)
  show ComputableIn {baireOracle x} fun n => if baireToCantor x n = true then 1 else 0
  refine ci_of_eq h fun n => ?_
  show (if (bstate x n).2 = 0 then 0 else 1) = if baireToCantor x n = true then 1 else 0
  rw [B_state]
  by_cases h0 : (bstate x n).2 = 0 <;> simp [h0]

def bpred (x : ℕ → ℕ) (s j : ℕ) : Bool :=
  decide ((if baireToCantor x (s + j) = true then 1 else 0 : ℕ) = 0)

theorem bpred_ex (x : ℕ → ℕ) (s : ℕ) : ∃ j, bpred x s j = true := by
  refine ⟨bstart x s + x s - s, ?_⟩
  have h := bstart_ge x s
  simp only [bpred]
  rw [show s + (bstart x s + x s - s) = bstart x s + x s by omega, b_block_false]
  simp

theorem bfind_eq (x : ℕ → ℕ) (k : ℕ) : Nat.find (bpred_ex x (bstart x k)) = x k := by
  rw [Nat.find_eq_iff]
  refine ⟨?_, fun n hn => ?_⟩
  · simp [bpred, b_block_false]
  · simp [bpred, b_block_true x k n hn]

def bS (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ s => s + Nat.find (bpred_ex x s) + 1) k

theorem bS_eq (x : ℕ → ℕ) : ∀ k, bS x k = bstart x k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show bS x k + Nat.find (bpred_ex x (bS x k)) + 1 = bstart x (k + 1)
    rw [ih, bfind_eq, bstart_succ]

theorem part10b (x : ℕ → ℕ) :
    TuringReducible (baireOracle x) (cantorOracle (baireToCantor x)) := by
  show ComputableIn {cantorOracle (baireToCantor x)} x
  have hcb : ComputableIn {cantorOracle (baireToCantor x)}
      (fun n => if baireToCantor x n = true then 1 else 0) := ci_oracle (Set.mem_singleton _)
  have hp : ComputableIn {cantorOracle (baireToCantor x)} fun z : ℕ × ℕ => bpred x z.1 z.2 := by
    have h1 := ci_comp hcb (Primrec.computableIn (f := fun z : ℕ × ℕ => z.1 + z.2)
      Primrec.nat_add)
    have h2 := ci_comp (Primrec.computableIn (f := fun m : ℕ => decide (m = 0))
      (Primrec.eq.decide.comp Primrec.id (Primrec.const 0))) h1
    exact ci_of_eq h2 fun z => rfl
  have hF := ci_find hp (bpred_ex x)
  have hstep : ComputableIn {cantorOracle (baireToCantor x)}
      fun s : ℕ => s + Nat.find (bpred_ex x s) + 1 :=
    ci_of_eq (ci_comp (Primrec.computableIn (f := fun u : ℕ × ℕ => u.1 + u.2 + 1)
      (Primrec.nat_add.comp Primrec.nat_add (Primrec.const 1)))
      (ci_pair ComputableIn.id hF)) fun s => rfl
  have hbS : ComputableIn {cantorOracle (baireToCantor x)} (bS x) :=
    ci_of_eq (ci_nat_rec (f := id) (g := fun _ => 0)
      (h := fun _ p => p.2 + Nat.find (bpred_ex x p.2) + 1)
      ComputableIn.id (ComputableIn.const 0)
      (ci_comp (f := fun s : ℕ => s + Nat.find (bpred_ex x s) + 1) hstep (Primrec.snd.comp Primrec.snd).computableIn)) fun k => rfl
  refine ci_of_eq (ci_comp hF hbS) fun k => ?_
  show Nat.find (bpred_ex x (bS x k)) = x k
  rw [bS_eq, bfind_eq]


def dstep (s : List ℕ × ℕ) (b : Bool) : List ℕ × ℕ := cond b (s.1, s.2 + 1) (s.1 ++ [s.2], 0)

def dec (w : List Bool) : List ℕ × ℕ := w.foldl dstep ([], 0)

def extL (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

theorem dec_snoc (w : List Bool) (b : Bool) : dec (w ++ [b]) = dstep (dec w) b := by
  simp only [dec, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem extL_of_mem {a : List ℕ} {y : ℕ → ℕ} (hy : y ∈ gcyl a) :
    ∀ i < a.length, extL a i = y i := by
  intro i hi
  rw [mem_gcyl] at hy
  rw [hy i hi, extL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem bit_at {a : List ℕ} {y : ℕ → ℕ} (hy : y ∈ gcyl a) {r : ℕ} (hr : r ≤ y a.length) :
    baireToCantor y (bstart (extL a) a.length + r) = decide (r < y a.length) := by
  rw [bstart_congr a.length (extL_of_mem hy), b_block]
  rcases Nat.lt_or_eq_of_le hr with h | h
  · rw [aux_lt y a.length r (y a.length) h]
    exact (decide_eq_true h).symm
  · rw [h, aux_self]
    simp

theorem dec_spec (w : List Bool) :
    bstart (extL (dec w).1) (dec w).1.length + (dec w).2 = w.length ∧
    ∀ y : ℕ → ℕ, (baireToCantor y ∈ gcyl w ↔
      y ∈ gcyl (dec w).1 ∧ (dec w).2 ≤ y (dec w).1.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun y => ?_⟩
    show baireToCantor y ∈ gcyl [] ↔ y ∈ gcyl [] ∧ 0 ≤ y 0
    exact ⟨fun _ => ⟨mem_gcyl.2 fun i h => absurd h (Nat.not_lt_zero i), Nat.zero_le _⟩,
      fun _ => mem_gcyl.2 fun i h => absurd h (Nat.not_lt_zero i)⟩
  | append_singleton w b ih =>
    rw [dec_snoc]
    generalize dec w = d at ih ⊢
    obtain ⟨a, r⟩ := d
    obtain ⟨hlen, hmem⟩ := ih
    try simp only at hlen hmem
    cases b
    · show bstart (extL (a ++ [r])) (a ++ [r]).length + 0 = (w ++ [false]).length ∧
        ∀ y : ℕ → ℕ, (baireToCantor y ∈ gcyl (w ++ [false]) ↔
          y ∈ gcyl (a ++ [r]) ∧ 0 ≤ y (a ++ [r]).length)
      have hext : ∀ i < a.length, extL (a ++ [r]) i = extL a i := by
        intro i hi
        simp only [extL, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hextr : extL (a ++ [r]) a.length = r := by
        simp only [extL, List.getD_eq_getElem?_getD, List.getElem?_concat_length,
          Option.getD_some]
      refine ⟨?_, fun y => ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rw [bstart_succ, bstart_congr a.length hext, hextr]
        omega
      · simp only [mem_gcyl_snoc]
        rw [hmem y]
        constructor
        · rintro ⟨⟨hya, hr⟩, hb⟩
          rw [← hlen, bit_at hya hr] at hb
          have := of_decide_eq_false hb
          exact ⟨⟨hya, by omega⟩, Nat.zero_le _⟩
        · rintro ⟨⟨hya, hyr⟩, -⟩
          refine ⟨⟨hya, hyr.ge⟩, ?_⟩
          rw [← hlen, bit_at hya hyr.ge]
          exact decide_eq_false (by omega)
    · show bstart (extL a) a.length + (r + 1) = (w ++ [true]).length ∧
        ∀ y : ℕ → ℕ, (baireToCantor y ∈ gcyl (w ++ [true]) ↔
          y ∈ gcyl a ∧ r + 1 ≤ y a.length)
      refine ⟨?_, fun y => ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [mem_gcyl_snoc]
        rw [hmem y]
        constructor
        · rintro ⟨⟨hya, hr⟩, hb⟩
          rw [← hlen, bit_at hya hr] at hb
          have := of_decide_eq_true hb
          exact ⟨hya, by omega⟩
        · rintro ⟨hya, hr⟩
          refine ⟨⟨hya, by omega⟩, ?_⟩
          rw [← hlen, bit_at hya (by omega)]
          exact decide_eq_true (by omega)

theorem dec_primrec : Primrec dec := by
  have hd : Primrec fun z : (List ℕ × ℕ) × Bool => dstep z.1 z.2 :=
    Primrec.cond Primrec.snd
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
      (Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
  exact Primrec.of_eq (Primrec.list_foldl (f := fun w : List Bool => w)
    (g := fun _ => (([] : List ℕ), 0)) (h := fun _ p => dstep p.1 p.2)
    Primrec.id (Primrec.const _) (hd.comp Primrec.snd)) fun w => rfl


def pullB (p : List Bool × ℕ) : Option (List ℕ) := some ((dec p.1).1 ++ [(dec p.1).2 + p.2])

theorem pullB_primrec : Primrec pullB :=
  Primrec.of_eq (Primrec.option_some.comp (Primrec.list_concat.comp
    (Primrec.fst.comp (dec_primrec.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.snd.comp (dec_primrec.comp Primrec.fst)) Primrec.snd)))
    fun p => rfl

theorem pullB_spec (w : List Bool) :
    baireToCantor ⁻¹' cantorCyl w = ⋃ k, optSet baireCyl (pullB (w, k)) := by
  ext y
  rw [Set.mem_iUnion]
  change baireToCantor y ∈ gcyl w ↔ ∃ k, y ∈ gcyl ((dec w).1 ++ [(dec w).2 + k])
  rw [(dec_spec w).2 y]
  constructor
  · rintro ⟨hya, hr⟩
    refine ⟨y (dec w).1.length - (dec w).2, ?_⟩
    rw [mem_gcyl_snoc]
    exact ⟨hya, by omega⟩
  · rintro ⟨k, hk⟩
    rw [mem_gcyl_snoc] at hk
    exact ⟨hk.1, by omega⟩

theorem part11 (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ)) (x : ℕ → ℕ)
    (hx : IsMLRandom baireCyl O μ x) :
    IsMLRandom cantorCyl O (Measure.map baireToCantor μ) (baireToCantor x) :=
  push_random baireToCantor μ O part9 pullB pullB_primrec.computableIn pullB_spec x hx


def Tset (a : List ℕ) (r : ℕ) : Set (ℕ → ℕ) :=
  gcyl a ∩ (fun y : ℕ → ℕ => y a.length) ⁻¹' Set.Ici r

theorem mem_Tset {a : List ℕ} {r : ℕ} {y : ℕ → ℕ} :
    y ∈ Tset a r ↔ y ∈ gcyl a ∧ r ≤ y a.length :=
  Iff.rfl

theorem Tset_zero (a : List ℕ) : Tset a 0 = gcyl a := by
  ext y
  rw [mem_Tset]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _⟩⟩

theorem Tset_split (a : List ℕ) (r : ℕ) : Tset a r = Tset a (r + 1) ∪ gcyl (a ++ [r]) := by
  ext y
  rw [Set.mem_union, mem_Tset, mem_Tset, mem_gcyl_snoc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h1, h.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨h1, by omega⟩

theorem Tset_disj (a : List ℕ) (r : ℕ) : Disjoint (Tset a (r + 1)) (gcyl (a ++ [r])) :=
  Set.disjoint_left.2 fun y h1 h2 => by
    rw [mem_Tset] at h1
    rw [mem_gcyl_snoc] at h2
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    omega

theorem preimage_B_eq (w : List Bool) :
    baireToCantor ⁻¹' cantorCyl w = Tset (dec w).1 (dec w).2 := by
  ext y
  exact (dec_spec w).2 y

def qsum (q : List ℕ × ℕ → ℕ) (a : List ℕ) (K r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + q (a ++ [j], K)) r

theorem approx_scale {t m : ℝ} {K : ℕ} (h : |t / 2 ^ K - m| ≤ (2⁻¹ : ℝ) ^ K) :
    |t - m * 2 ^ K| ≤ 1 := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have e1 : t - m * 2 ^ K = (t / 2 ^ K - m) * 2 ^ K := by
    rw [sub_mul, div_mul_cancel₀ t hK.ne']
  have e2 : (2⁻¹ : ℝ) ^ K * 2 ^ K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow]
  rw [e1, abs_mul, abs_of_pos hK]
  calc |t / 2 ^ K - m| * 2 ^ K ≤ (2⁻¹ : ℝ) ^ K * 2 ^ K := mul_le_mul_of_nonneg_right h hK.le
    _ = 1 := e2

theorem qsum_bound (μ : Measure (ℕ → ℕ)) [IsFiniteMeasure μ] (q : List ℕ × ℕ → ℕ)
    (hq : ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k)
    (a : List ℕ) (K : ℕ) : ∀ r : ℕ,
    |((q (a, K) : ℝ) - (qsum q a K r : ℝ)) - (μ (Tset a r)).toReal * 2 ^ K| ≤ r + 1 := by
  intro r
  induction r with
  | zero =>
    rw [show qsum q a K 0 = 0 from rfl, Tset_zero]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact approx_scale (hq a K)
  | succ r ih =>
    have hsplit : (μ (Tset a r)).toReal =
        (μ (Tset a (r + 1))).toReal + (μ (gcyl (a ++ [r]))).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union (Tset_disj a r) (measurableSet_gcyl _), ← Tset_split]
    have h1 := approx_scale (hq (a ++ [r]) K)
    rw [show qsum q a K (r + 1) = qsum q a K r + q (a ++ [r], K) from rfl]
    rw [hsplit, add_mul] at ih
    rw [abs_le] at ih h1 ⊢
    push_cast
    constructor
    · linarith [ih.1, ih.2, h1.1, h1.2]
    · linarith [ih.1, ih.2, h1.1, h1.2]

theorem round_bound (A S : ℕ) (T : ℝ) (k r : ℕ) (hT : 0 ≤ T)
    (h : |((A : ℝ) - S) - T * 2 ^ (k + r + 1)| ≤ r + 1) :
    |(((A + 2 ^ r - S) / 2 ^ (r + 1) : ℕ) : ℝ) / 2 ^ k - T| ≤ (2⁻¹ : ℝ) ^ k := by
  have hr : (r : ℝ) + 1 ≤ 2 ^ r := by
    have h0 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    exact_mod_cast h0
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hE : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by
    rw [pow_succ]
    ring
  have h2 : (2 : ℝ) ^ (k + r + 1) = 2 ^ k * 2 ^ (r + 1) := by
    rw [show k + r + 1 = k + (r + 1) by omega, pow_add]
  rw [h2, abs_le] at h
  obtain ⟨hl, hu⟩ := h
  have hTP : 0 ≤ T * (2 ^ k * 2 ^ (r + 1)) := by positivity
  have hSA : S ≤ A + 2 ^ r := by
    have : (S : ℝ) ≤ A + 2 ^ r := by linarith
    exact_mod_cast this
  have hNr : ((A + 2 ^ r - S : ℕ) : ℝ) = A + 2 ^ r - S := by
    rw [Nat.cast_sub hSA, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have hdm := Nat.div_add_mod (A + 2 ^ r - S) (2 ^ (r + 1))
  have hml := Nat.mod_lt (A + 2 ^ r - S) (show 0 < 2 ^ (r + 1) by positivity)
  generalize (A + 2 ^ r - S) / 2 ^ (r + 1) = Q at hdm ⊢
  generalize (A + 2 ^ r - S) % 2 ^ (r + 1) = R at hdm hml
  have hdmR : (2 : ℝ) ^ (r + 1) * Q + R = A + 2 ^ r - S := by
    rw [← hNr]
    exact_mod_cast hdm
  have hmlR : (R : ℝ) < 2 ^ (r + 1) := by exact_mod_cast hml
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hE0 : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  have hup : (2 : ℝ) ^ (r + 1) * Q ≤ 2 ^ (r + 1) * (T * 2 ^ k + 1) := by
    linarith
  have hlo : (2 : ℝ) ^ (r + 1) * (T * 2 ^ k - 1) < 2 ^ (r + 1) * Q := by
    linarith
  have hQu : (Q : ℝ) ≤ T * 2 ^ k + 1 := le_of_mul_le_mul_left hup hE0
  have hQl : T * 2 ^ k - 1 < (Q : ℝ) := lt_of_mul_lt_mul_left hlo hE0.le
  rw [inv_pow, abs_le]
  have e : (Q : ℝ) / 2 ^ k - T = ((Q : ℝ) - T * 2 ^ k) / 2 ^ k := by
    rw [sub_div, mul_div_cancel_right₀ T hP.ne']
  rw [e]
  constructor
  · rw [le_div_iff₀ hP, neg_mul, inv_mul_cancel₀ hP.ne']
    linarith
  · rw [div_le_iff₀ hP, inv_mul_cancel₀ hP.ne']
    linarith

def qpush (q : List ℕ × ℕ → ℕ) (p : List Bool × ℕ) : ℕ :=
  (q ((dec p.1).1, p.2 + (dec p.1).2 + 1) + 2 ^ (dec p.1).2 -
    qsum q (dec p.1).1 (p.2 + (dec p.1).2 + 1) (dec p.1).2) / 2 ^ ((dec p.1).2 + 1)

set_option maxHeartbeats 1000000 in
theorem qpush_ci {O : Set (ℕ →. ℕ)} {q : List ℕ × ℕ → ℕ} (hq : ComputableIn O q) :
    ComputableIn O (qpush q) := by
  have hD : Primrec fun p : List Bool × ℕ => dec p.1 := dec_primrec.comp Primrec.fst
  have hK : Primrec fun p : List Bool × ℕ => p.2 + (dec p.1).2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp hD))
      (Primrec.const 1)
  have hA : ComputableIn O fun p : List Bool × ℕ => q ((dec p.1).1, p.2 + (dec p.1).2 + 1) :=
    ci_comp hq (Primrec.pair (Primrec.fst.comp hD) hK).computableIn
  have hstep : ComputableIn O fun z : (List Bool × ℕ) × (ℕ × ℕ) =>
      z.2.2 + q ((dec z.1.1).1 ++ [z.2.1], z.1.2 + (dec z.1.1).2 + 1) := by
    have harg : Primrec fun z : (List Bool × ℕ) × (ℕ × ℕ) =>
        ((dec z.1.1).1 ++ [z.2.1], z.1.2 + (dec z.1.1).2 + 1) :=
      Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp (hD.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)) (hK.comp Primrec.fst)
    exact ci_comp (Primrec.computableIn (f := fun u : ℕ × ℕ => u.1 + u.2) Primrec.nat_add)
      (ci_pair (Primrec.snd.comp Primrec.snd).computableIn (ci_comp hq harg.computableIn))
  have hS : ComputableIn O fun p : List Bool × ℕ =>
      qsum q (dec p.1).1 (p.2 + (dec p.1).2 + 1) (dec p.1).2 :=
    ci_of_eq (ci_nat_rec (f := fun p : List Bool × ℕ => (dec p.1).2) (g := fun _ => 0)
      (h := fun p z => z.2 + q ((dec p.1).1 ++ [z.1], p.2 + (dec p.1).2 + 1))
      (Primrec.snd.comp hD).computableIn (ComputableIn.const 0) hstep) fun p => rfl
  have hΦ : Primrec fun z : (ℕ × ℕ) × (List Bool × ℕ) =>
      (z.1.1 + 2 ^ (dec z.2.1).2 - z.1.2) / 2 ^ ((dec z.2.1).2 + 1) := by
    have hr : Primrec fun z : (ℕ × ℕ) × (List Bool × ℕ) => (dec z.2.1).2 :=
      Primrec.snd.comp (hD.comp Primrec.snd)
    exact Primrec.nat_div.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (primrec_pow.comp (Primrec.const 2) hr)) (Primrec.snd.comp Primrec.fst))
      (primrec_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hr (Primrec.const 1)))
  exact ci_of_eq (ci_comp hΦ.computableIn (ci_pair (ci_pair hA hS) ComputableIn.id))
    fun p => rfl

theorem part12 (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ))
    (hμ : IsComputableMeasure baireCyl O μ) :
    IsComputableMeasure cantorCyl O (Measure.map baireToCantor μ) := by
  obtain ⟨q, hqc, hq⟩ := hμ
  have hq' : ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k := hq
  refine ⟨qpush q, qpush_ci hqc, fun w k => ?_⟩
  rw [Measure.map_apply part9 (measurableSet_cantorCyl w), preimage_B_eq w]
  exact round_bound _ _ _ k (dec w).2 ENNReal.toReal_nonneg
    (qsum_bound μ q hq' (dec w).1 (k + (dec w).2 + 1) (dec w).2)


theorem part13 (μ : Measure (ℕ → ℕ)) (hσ : SigmaFinite μ) (hμ : μ ≠ 0) :
    ∃ μ' : Measure (ℕ → ℕ), IsProbabilityMeasure μ' ∧ μ ≪ μ' ∧ μ' ≪ μ ∧
      (∀ x, 0 < μ {x} ↔ 0 < μ' {x}) := by
  haveI : NeZero μ := ⟨hμ⟩
  refine ⟨μ.toFinite, inferInstance, absolutelyContinuous_toFinite μ,
    toFinite_absolutelyContinuous μ, fun x => ?_⟩
  simp only [pos_iff_ne_zero, ne_eq, toFinite_apply_eq_zero_iff]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_499442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ O x hx
    exact Sol.atom_random _ O μ x hx
  · intro μ O x hx
    exact Sol.atom_random _ O μ x hx
  · intro μ _ x hμ hx
    exact Sol.part3 μ x hμ hx
  · intro x O
    exact Sol.part4 x O
  · intro x O
    exact Sol.part5 x O
  · intro μ h x
    exact Sol.part6 μ h x
  · rintro F μ O hF ⟨pull, hpc, hpull⟩ x hx
    exact Sol.push_random F μ O hF pull hpc
      (fun w => (hpull w).trans (Set.iUnion_congr fun k => by cases pull (w, k) <;> rfl)) x hx
  · exact Sol.part8
  · exact Sol.part9
  · intro x
    exact And.intro (Sol.part10a x) (Sol.part10b x)
  · intro μ O x hx
    exact Sol.part11 μ O x hx
  · intro μ _ O hμ
    exact Sol.part12 μ O hμ
  · intro μ hσ hμ
    exact Sol.part13 μ hσ hμ
