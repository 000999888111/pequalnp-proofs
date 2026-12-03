import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131524_aux

theorem PEqualNP.Outside.L_meta_131524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376837330026572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131524_aux.witness (by decide +kernel)
