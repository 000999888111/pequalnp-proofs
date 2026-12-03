import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131050 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12514939328135167747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.and, [0, 5]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.and, [4, 9]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.not, [8]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.not, [10]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.and, [13, 15]⟩],
      output := 16 } (by decide +kernel)
