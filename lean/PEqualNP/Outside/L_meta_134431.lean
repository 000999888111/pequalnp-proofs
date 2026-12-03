import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134431

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 4]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [0, 9]⟩,
      ⟨.or, [3, 10]⟩,
      ⟨.not, [11]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.and, [7, 9]⟩,
      ⟨.and, [6, 14]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.or, [15, 16]⟩],
      output := 17 }

end PEqualNP.Outside.L_meta_134431

theorem PEqualNP.Outside.L_meta_134431 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3664805145865355348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134431.witness (by decide +kernel)
