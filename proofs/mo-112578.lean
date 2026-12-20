import OMAStatements.S_mo_112578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L tW tS tD tX a u v V i j χ cls add z U dbl twice br rel deg
    hinj hdec hUz hdz hUadd hdadd hUd hUbr hbr1 hbr2 hclsu hclsv hVi hχi hHEP hext hrel hdeg
  have hfold : ∀ l : List (L × L),
      U (l.foldr (fun p r => add (br p.1 p.2) r) z) =
        dbl (dbl (l.foldr (fun p r => add (br p.1 p.2) r) z)) := by
    intro l
    induction l with
    | nil =>
      show U z = dbl (dbl z)
      rw [hUz, hdz, hdz]
    | cons b t ih =>
      show U (add (br b.1 b.2) (t.foldr (fun p r => add (br p.1 p.2) r) z)) =
        dbl (dbl (add (br b.1 b.2) (t.foldr (fun p r => add (br p.1 p.2) r) z)))
      rw [hUadd, ih, hUbr, hbr1, hbr2, hdadd, hdadd]
  have hU : ∀ x, U x = dbl (dbl x) := by
    intro x
    apply hinj
    obtain ⟨l, hl⟩ := hdec x
    rw [← hUd, hl, hfold l]
  have hcls : cls (a.comp v) = cls (u.comp a) := by
    rw [hclsv, hclsu, hU]
  obtain ⟨e, he1, he2⟩ := hHEP (χ.comp V) (a.comp v) (u.comp a)
    (fun s => by
      show χ (V (i s)) = j (a (v s))
      rw [hVi, hχi]) hcls
  obtain ⟨F, hF1, hF2⟩ := hext (j.comp u) e (fun s => (he1 s).trans rfl)
  refine ⟨F, ?_, hF1⟩
  have hFc : F.comp χ = e := by
    ext t
    exact hF2 t
  rw [hdeg F (fun w => ⟨u w, hF1 w⟩), hFc, he2, hrel]
