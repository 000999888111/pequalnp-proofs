import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838264016995123447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
        { op := .and, inputs := [0, 1] },
        { op := .or, inputs := [3, 6] },
        { op := .or, inputs := [2, 5] },
        { op := .or, inputs := [4, 7] },
        { op := .or, inputs := [1, 8] },
        { op := .not, inputs := [10] },
        { op := .not, inputs := [9] },
        { op := .and, inputs := [3, 4] },
        { op := .and, inputs := [6, 8] },
        { op := .or, inputs := [12, 14] },
        { op := .and, inputs := [11, 13] },
        { op := .or, inputs := [15, 16] }
      ],
      output := 17 }
    (by decide +kernel)
