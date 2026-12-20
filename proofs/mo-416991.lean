import OMAStatements.S_mo_416991

theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  intro B R G U mul one inv res lift hassoc hone_mul hmul_one hinv_mul hmul_inv hres_one
    hres_mul c d _ _
  constructor
  · rintro ⟨F, hE, hN, hT, -⟩
    refine ⟨fun t u => F t u (one t), ?_, ?_⟩
    · intro s t r u
      show res s t r (F t u (one t)) = F s (lift s t r u) (one s)
      rw [hN, hres_one]
    · intro t u v
      show mul t (F t u (one t)) (c t u v) = mul t (d t u v) (F t v (one t))
      rw [← hE, hone_mul, ← hT, hmul_one]
  · rintro ⟨h, hN, hT⟩
    refine ⟨fun t u x => mul t (h t u) x, ?_, ?_, ?_, ?_⟩
    · intro t u x y
      exact (hassoc t (h t u) x y).symm
    · intro s t r u x
      show res s t r (mul t (h t u) x) = mul s (h s (lift s t r u)) (res s t r x)
      rw [hres_mul, hN]
    · intro t u v x
      show mul t (h t u) (mul t (c t u v) x) = mul t (d t u v) (mul t (h t v) x)
      rw [← hassoc, hT, hassoc]
    · intro t u
      refine ⟨fun x => mul t (inv t (h t u)) x, ?_, ?_⟩
      · intro x
        show mul t (inv t (h t u)) (mul t (h t u) x) = x
        rw [← hassoc, hinv_mul, hone_mul]
      · intro x
        show mul t (h t u) (mul t (inv t (h t u)) x) = x
        rw [← hassoc, hmul_inv, hone_mul]
