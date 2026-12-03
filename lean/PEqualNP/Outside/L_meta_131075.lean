import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723393035438264042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
        { op := .or, inputs := [2, 3] },
        { op := .and, inputs := [0, 4] },
        { op := .or, inputs := [3, 7] },
        { op := .and, inputs := [1, 5] },
        { op := .and, inputs := [2, 8] },
        { op := .and, inputs := [1, 6] },
        { op := .or, inputs := [0, 11] },
        { op := .not, inputs := [10] },
        { op := .and, inputs := [12, 13] },
        { op := .not, inputs := [9] },
        { op := .or, inputs := [7, 15] },
        { op := .and, inputs := [14, 16] }
      ],
      output := 17 }
    (by decide +kernel)
