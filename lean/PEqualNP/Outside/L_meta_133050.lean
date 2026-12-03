import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133050_aux

theorem PEqualNP.Outside.L_meta_133050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71996316805613636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133050_aux.witness (by decide +kernel)
