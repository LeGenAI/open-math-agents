import OMAStatements.S_mo_285042
import Mathlib

namespace Sol

theorem kill {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P Q : R)
    (hc : IsCoprime P Q) (x : M) (h1 : P • x = 0) (h2 : Q • x = 0) : x = 0 := by
  obtain ⟨u, w, huw⟩ := hc
  calc x = (u * P + w * Q) • x := by rw [huw, one_smul]
    _ = u • (P • x) + w • (Q • x) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q
    hev hcop hPF hQB hQL hqs hE0 hEs hEi hδ
  have hPV : ∀ v : V, P • v = 0 := by
    intro v
    apply hev
    rw [map_smul, hPF, map_zero]
  have hd : ∀ n < i, d n = 0 := by
    intro n hn
    apply LinearMap.ext
    intro x
    rw [LinearMap.zero_apply]
    apply Sol.kill P Q hcop (d n x)
    · rw [← map_smul]
      have hx : P • x = 0 := by
        apply Subtype.ext
        simp [hPV]
      rw [hx, map_zero]
    · obtain ⟨y, hy⟩ := hqs n hn (d n x)
      rw [← hy, ← map_smul]
      have hy0 : Q • y = 0 := by
        apply Subtype.ext
        simp [hQL n hn]
      rw [hy0, map_zero]
  have hEtop : ∀ n, n ≤ i → E n = ⊤ := by
    intro n
    induction n with
    | zero => intro _; exact hE0
    | succ n ih =>
      intro hn
      have hEn := ih (by omega)
      rw [eq_top_iff]
      intro v _
      rw [hEs n (by omega) v]
      refine ⟨by simp [hEn], ?_⟩
      simp [hd n (by omega)]
  have hsurj : Function.Surjective edge := by
    intro v
    exact (hEi v).1 (by simp [hEtop i le_rfl])
  refine ⟨hd, hsurj, ?_⟩
  obtain ⟨u, w, huw⟩ := hcop
  intro v
  obtain ⟨y, hy⟩ := hsurj v
  obtain ⟨a, ha⟩ := (hδ ((w * Q) • y)).1 (by rw [map_smul, mul_smul, hQB, smul_zero])
  refine ⟨a, ?_⟩
  rw [LinearMap.comp_apply, ha, map_smul, hy]
  have h1 : (u * P + w * Q) • v = v := by rw [huw, one_smul]
  rw [add_smul, mul_smul u P v, hPV, smul_zero, zero_add] at h1
  exact h1
