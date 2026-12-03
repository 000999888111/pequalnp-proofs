import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133989_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133989_aux

theorem PEqualNP.Outside.L_meta_133989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (728170164281412104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133989_aux.witness (by decide +kernel)
