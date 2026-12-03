import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [10, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134266_aux

theorem PEqualNP.Outside.L_meta_134266 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10030519124177029120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134266_aux.witness (by decide +kernel)
