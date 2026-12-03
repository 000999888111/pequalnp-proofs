import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135122_aux

theorem PEqualNP.Outside.L_meta_135122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18371870583418126064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135122_aux.witness (by decide +kernel)
