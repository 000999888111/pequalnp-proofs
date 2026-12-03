import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7595 :
    ∀ {R : Type} [CommRing R],
      Matrix.det (Matrix.of (fun i j : Fin 4 =>
        if i.val + j.val = 3 ∨ (i.val = 3 ∧ j.val = 3) then (1 : R) else 0)) = 1 := by
  intro R _
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring
