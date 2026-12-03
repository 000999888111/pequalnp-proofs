import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131656_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131656_aux

theorem PEqualNP.Outside.L_meta_131656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421931271934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131656_aux.witness (by decide +kernel)
