import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134082_aux

theorem PEqualNP.Outside.L_meta_134082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707658196106346580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134082_aux.witness (by decide +kernel)
