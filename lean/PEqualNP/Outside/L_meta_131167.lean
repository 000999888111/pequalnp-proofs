import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131167

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 8]⟩,
    ⟨.or, [7, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [6]⟩,
    ⟨.not, [12]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131167

theorem PEqualNP.Outside.L_meta_131167 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12151837295171075843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_131167.witness (by decide +kernel)
