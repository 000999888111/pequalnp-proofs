import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_135175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498682043048096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  apply PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 8]⟩,
        ⟨.and, [7, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩,
        ⟨.or, [11, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [12, 16]⟩,
        ⟨.and, [14, 17]⟩],
      output := 18 }
  decide +kernel
