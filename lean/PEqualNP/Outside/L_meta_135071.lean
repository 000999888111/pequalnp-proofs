import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135071_aux

theorem PEqualNP.Outside.L_meta_135071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229779626840100544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135071_aux.witness (by decide +kernel)
