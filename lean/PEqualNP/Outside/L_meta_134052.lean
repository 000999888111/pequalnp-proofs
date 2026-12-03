import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134052_aux

theorem PEqualNP.Outside.L_meta_134052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6331876220100201600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134052_aux.witness (by decide +kernel)
