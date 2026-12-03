import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131756_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_131756_aux

theorem PEqualNP.Outside.L_meta_131756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472333815268646912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131756_aux.witness (by decide +kernel)
