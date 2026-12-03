import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134916_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134916_aux

theorem PEqualNP.Outside.L_meta_134916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757391055306293298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134916_aux.witness (by decide +kernel)
