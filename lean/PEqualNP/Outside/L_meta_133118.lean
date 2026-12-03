import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133118_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133118_aux

theorem PEqualNP.Outside.L_meta_133118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422812859466577933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133118_aux.witness (by decide +kernel)
