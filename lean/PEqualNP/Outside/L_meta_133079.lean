import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133079_aux

theorem PEqualNP.Outside.L_meta_133079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683086684571658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133079_aux.witness (by decide +kernel)
