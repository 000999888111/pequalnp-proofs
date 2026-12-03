import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134188_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134188_aux

theorem PEqualNP.Outside.L_meta_134188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689309077716602784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134188_aux.witness (by decide +kernel)
