import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_131131 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084917835128828915 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩,
        ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [4, 12]⟩,
        ⟨.or, [2, 11]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩],
      output := 17 }
  decide +kernel
