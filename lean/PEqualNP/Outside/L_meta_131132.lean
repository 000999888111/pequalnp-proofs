import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131132 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302607774615319871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
      ⟨.and, [0, 3]⟩,
      ⟨.and, [4, 5]⟩,
      ⟨.and, [1, 2]⟩,
      ⟨.or, [5, 8]⟩,
      ⟨.not, [9]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [2, 13]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.and, [14, 15]⟩,
      ⟨.or, [12, 16]⟩],
      output := 17 } (by decide +kernel)
