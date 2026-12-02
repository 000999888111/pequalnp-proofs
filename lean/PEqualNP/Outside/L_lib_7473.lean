import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7473 :
    let ePlus : List (Fin 8 × Fin 8) :=
      [(0, 1), (0, 2), (0, 3), (1, 3), (1, 6), (1, 7), (2, 4), (2, 5), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6)]
    let eMinus : List (Fin 8 × Fin 8) :=
      [(0, 1), (0, 3), (0, 7), (1, 2), (1, 3), (1, 4), (2, 3), (2, 6), (3, 4), (4, 5), (5, 6), (5, 7), (6, 7)]
    let adjPlus : Fin 8 → Fin 8 → Bool :=
      fun u v => ePlus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    let adjMinus : Fin 8 → Fin 8 → Bool :=
      fun u v => eMinus.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
    ∀ v : Fin 8,
      ((Finset.univ : Finset (Fin 8)).filter (fun w => adjPlus v w = true)).card =
      ((Finset.univ : Finset (Fin 8)).filter (fun w => adjMinus v w = true)).card := by
  dsimp only
  decide +kernel
