import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132541_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [15, 9]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132541_aux

theorem PEqualNP.Outside.L_meta_132541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132541_aux.witness (by decide +kernel)
