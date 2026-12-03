import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134493_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134493_aux

theorem PEqualNP.Outside.L_meta_134493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442916020897884847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134493_aux.witness (by decide +kernel)
