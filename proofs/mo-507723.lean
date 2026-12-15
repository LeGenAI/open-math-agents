import OMAStatements.S_mo_507723

namespace SymplecticCRTProof

open OMA.S_mo_507723

-- The two reductions agree with CRT since ring maps out of a ZMod are unique.
lemma crt_entry {m n k : ℕ} (h : Nat.Coprime m n)
    (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)))
    (i j : Fin k ⊕ Fin k) :
    ZMod.chineseRemainder h (A i j) = (redL m n k A i j, redR m n k A i j) := by
  have e := RingHom.ext_zmod (ZMod.chineseRemainder h).toRingHom
    ((ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)))
  exact RingHom.congr_fun e (A i j)

lemma eq_of_reductions {m n k : ℕ} (h : Nat.Coprime m n)
    {A D : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))}
    (hL : redL m n k A = redL m n k D) (hR : redR m n k A = redR m n k D) :
    A = D := by
  apply Matrix.ext
  intro i j
  apply (ZMod.chineseRemainder h).injective
  rw [crt_entry h A i j, crt_entry h D i j, hL, hR]

lemma lift_matrices {m n k : ℕ} (h : Nat.Coprime m n)
    (B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod m))
    (C : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod n)) :
    ∃ A, redL m n k A = B ∧ redR m n k A = C := by
  let A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)) :=
    Matrix.of fun i j => (ZMod.chineseRemainder h).symm (B i j, C i j)
  have he (i j : Fin k ⊕ Fin k) :
      (redL m n k A i j, redR m n k A i j) = (B i j, C i j) := by
    rw [← crt_entry h A i j]
    exact (ZMod.chineseRemainder h).apply_symm_apply (B i j, C i j)
  refine ⟨A, ?_, ?_⟩
  · exact Matrix.ext fun i j => congrArg Prod.fst (he i j)
  · exact Matrix.ext fun i j => congrArg Prod.snd (he i j)

lemma mapped_form_eq {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (f : R →+* S) (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R)
    (hA : A.map f ∈ Matrix.symplecticGroup (Fin k) S) :
    (A * Matrix.J (Fin k) R * A.transpose).map f = (Matrix.J (Fin k) R).map f := by
  simp only [Matrix.map_mul, Matrix.map_J, Matrix.transpose_map]
  exact SymplecticGroup.mem_iff.mp hA

lemma mem_of_reductions {m n k : ℕ} (h : Nat.Coprime m n)
    {A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))}
    (hL : redL m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod m))
    (hR : redR m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod n)) :
    A ∈ Matrix.symplecticGroup (Fin k) (ZMod (m * n)) := by
  apply SymplecticGroup.mem_iff.mpr
  apply eq_of_reductions h
  · exact mapped_form_eq (ZMod.castHom (dvd_mul_right m n) (ZMod m)) A hL
  · exact mapped_form_eq (ZMod.castHom (dvd_mul_left n m) (ZMod n)) A hR

theorem main_proof :
    ∀ (m n k : ℕ), Nat.Coprime m n →
      (∀ A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)),
          redL m n k (A * B) = redL m n k A * redL m n k B ∧
          redR m n k (A * B) = redR m n k A * redR m n k B) ∧
      (∀ A ∈ Matrix.symplecticGroup (Fin k) (ZMod (m * n)),
          redL m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod m) ∧
          redR m n k A ∈ Matrix.symplecticGroup (Fin k) (ZMod n)) ∧
      (∀ B ∈ Matrix.symplecticGroup (Fin k) (ZMod m),
        ∀ C ∈ Matrix.symplecticGroup (Fin k) (ZMod n),
          ∃! A, A ∈ Matrix.symplecticGroup (Fin k) (ZMod (m * n)) ∧
            redL m n k A = B ∧ redR m n k A = C) := by
  intro m n k h
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    unfold redL redR
    exact ⟨Matrix.map_mul (f := ZMod.castHom (dvd_mul_right m n) (ZMod m)),
      Matrix.map_mul (f := ZMod.castHom (dvd_mul_left n m) (ZMod n))⟩
  · intro A hA
    exact ⟨SymplecticGroup.map_mem hA (ZMod.castHom (dvd_mul_right m n) (ZMod m)),
      SymplecticGroup.map_mem hA (ZMod.castHom (dvd_mul_left n m) (ZMod n))⟩
  · intro B hB C hC
    obtain ⟨A, hL, hR⟩ := lift_matrices h B C
    refine ⟨A, ⟨?_, hL, hR⟩, ?_⟩
    · apply mem_of_reductions h
      · rw [hL]
        exact hB
      · rw [hR]
        exact hC
    · intro D hD
      exact eq_of_reductions h (hD.2.1.trans hL.symm) (hD.2.2.trans hR.symm)

end SymplecticCRTProof

theorem OMA.solution : type_of% @OMA.S_mo_507723.main := SymplecticCRTProof.main_proof
